import Proofs.quadratic_form_bounded_approx
import Proofs.polynomial_growth_subring

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B.approx_pair_polynomial_approximation_bounds_2
open Matrix almost_complex_lattice_automorphic automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.gram_matrix_invariance
open almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers (gamma_in_level3_implies_L_property group_action_preserves_subset action_composition_group_action_height_bounds_2 action_inv_right)
open automorphic_forms_lie_algebra.complex_structure_analytic_matrices (matrix_entrywise_analytic_complex_structure_analytic_matrices)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ Γ' : Subgroup (gl_int D.n)} {k k' : ℕ} {f f' : period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ} {γ : gl_int D.n}

def map_submodule_by_linear (γ : gl_int D.n) (F : period_domain_seminorm_axiom_bundle D.L D.y₀) : period_domain_seminorm_axiom_bundle D.L D.y₀ := (gl_int_to_matrix_R ℂ γ * of F :)
theorem transitivity_of (γ δ : gl_int D.n) (F : period_domain_seminorm_axiom_bundle D.L D.y₀) : map_submodule_by_linear (γ * δ) F = map_submodule_by_linear γ (map_submodule_by_linear δ F) := by
  rw [map_submodule_by_linear, gl_int_to_matrix_R_mul, Matrix.mul_assoc]; rfl
theorem one_one_id (F : period_domain_seminorm_axiom_bundle D.L D.y₀) : map_submodule_by_linear 1 F = F := by rw [map_submodule_by_linear, gl_int_to_matrix_R_one, Matrix.one_mul]; rfl
theorem relation_zero_one : modular_form_structure D.L D.y₀ Γ 0 1 := ⟨analyticOn_const, fun _ _ _ _ _ => (one_mul _).trans (pow_zero _), fun _ _ _ _ _ => rfl, 1, fun _ _ _ => by simp⟩
theorem relation_zero_k : modular_form_structure D.L D.y₀ Γ k 0 := ⟨analyticOn_const, fun _ _ _ _ _ => zero_mul _, fun _ _ _ _ _ => rfl, 0, fun _ _ _ => by simp⟩
theorem generating_mul (a : modular_form_structure D.L D.y₀ Γ k f) (b : modular_form_structure D.L D.y₀ Γ k' f') : modular_form_structure D.L D.y₀ Γ (k + k') (f * f') := by
  obtain ⟨C, c⟩ := a.bdd
  obtain ⟨C', c'⟩ := b.bdd
  refine ⟨a.holo.mul b.holo, fun J B u g d => ?_, fun γ v J B u => congrArg₂ (· * ·) (a.inv γ v J B u) (b.inv γ v J B u),
    |C| * C', fun J B u => ?_⟩
  · rw [pow_add]
    exact (mul_mul_mul_comm _ _ _ _).trans (congrArg₂ (· * ·) (a.wt J B u g d) (b.wt J B u g d))
  · rw [Pi.mul_apply, norm_mul, mul_pow, pow_add, mul_mul_mul_comm]
    exact mul_le_mul ((c J B u).trans (le_abs_self C)) (c' J B u) (by positivity) (abs_nonneg C)
theorem relation_additive_automorphic_form_group_action_relations (a : modular_form_structure D.L D.y₀ Γ k f) (b : modular_form_structure D.L D.y₀ Γ k f') : modular_form_structure D.L D.y₀ Γ k (f + f') := by
  obtain ⟨C, c⟩ := a.bdd
  obtain ⟨C', c'⟩ := b.bdd
  refine ⟨a.holo.add b.holo, fun J B u g d => ?_, fun γ v J B u => congrArg₂ (· + ·) (a.inv γ v J B u) (b.inv γ v J B u),
    2 * C + 2 * C', fun J B u => ?_⟩
  · exact (add_mul _ _ _).trans (congrArg₂ (· + ·) (a.wt J B u g d) (b.wt J B u g d))
  · refine (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f B) (f' B)) 2).trans add_sq_le)
      (by positivity)).trans ?_
    linarith [c J B u, c' J B u]
theorem relation_power_automorphic_form_group_action_relations (a : modular_form_structure D.L D.y₀ Γ k f) (j : ℕ) : modular_form_structure D.L D.y₀ Γ (k * j) (f ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact relation_zero_one
  | succ j h => rw [pow_succ]; exact generating_mul h a
theorem relation_finset_product {ι : Type} (s : Finset ι) {k : ι → ℕ} {f : ι → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ} (a : ∀ i, modular_form_structure D.L D.y₀ Γ (k i) (f i)) :
    modular_form_structure D.L D.y₀ Γ (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact relation_zero_one
  | cons i s n h => rw [Finset.sum_cons, Finset.prod_cons]; exact generating_mul (a i) h
theorem relation_conjugation_transfer (h : preserves_structure D.L D.y₀ γ) (a : modular_form_structure D.L D.y₀ Γ k f) (n : ∀ β ∈ Γ', γ * β * γ⁻¹ ∈ Γ) : modular_form_structure D.L D.y₀ Γ' k (f ∘ map_submodule_by_linear γ) :=
  ⟨a.holo.comp (fun F _ => ((matrix_entrywise_analytic_complex_structure_analytic_matrices.const (gl_int_to_matrix_R ℂ γ)).mul (matrix_entrywise_analytic_complex_structure_analytic_matrices.identity_is_polynomial_growth F)).iInf_mem_x.analyticWithinAt) fun _ ⟨_, u⟩ => ⟨_, GL_action_preserves_form h u⟩,
    fun _ B u g d => (congrArg (fun F => f F * g.det ^ k) (Matrix.mul_assoc (gl_int_to_matrix_R ℂ γ) (of B) g).symm).trans (a.wt _ _ (GL_action_preserves_form h u) g d),
    fun β v _ B u => (congrArg f (show map_submodule_by_linear γ (map_submodule_by_linear β B) = map_submodule_by_linear (γ * β * γ⁻¹) (map_submodule_by_linear γ B) by
      rw [← transitivity_of, ← transitivity_of, inv_mul_cancel_right])).trans (a.inv _ (n β v) _ _ (GL_action_preserves_form h u)),
    a.bdd.imp fun _ c _ B u => (congrArg (fun A => ‖f (map_submodule_by_linear γ B)‖ ^ 2 * ‖det A‖ ^ k) (GL_action_preserves_gram_matrix h (of B)).symm).trans_le
      (c _ _ (GL_action_preserves_form h u))⟩
theorem relation_vanishing_equiv (lv : F.theta_abelian_variety_heights) (h : γ ∈ D.tag_of 1) {x} : (∀ B, matrix_factorization_of_submodule D.L D.y₀ x B → f (map_submodule_by_linear γ B) = 0) ↔
    ∀ B, matrix_factorization_of_submodule D.L D.y₀ (multiplicative_action_instance γ x) B → f B = 0 :=
  ⟨fun z B u => by
    have := z (map_submodule_by_linear γ⁻¹ B) ((congrArg (matrix_factorization_of_submodule D.L D.y₀ · _) (action_inv_right γ x)).mp (GL_action_preserves_form (gamma_in_level3_implies_L_property lv (inv_mem h)) u))
    rwa [← transitivity_of, mul_inv_cancel, one_one_id] at this, fun z _ u => z _ (GL_action_preserves_form (gamma_in_level3_implies_L_property lv h) u)⟩
theorem tor (fr : good_tuple_structure_polynomial_representation_and_determinant_solvers.realization_and_frame_condition) {x} (u : x ∈ D.X) : ∃ B₀, matrix_factorization_of_submodule D.L D.y₀ x B₀ ∧ ∀ Γ k f, modular_form_structure D.L D.y₀ Γ k f → f B₀ = 0 →
    ∀ B, matrix_factorization_of_submodule D.L D.y₀ x B → f B = 0 := by
  obtain ⟨B, T, d, _, -, -, -, h⟩ := fr D
  refine ⟨_, (h x u).1, fun Γ k f a z F b => ?_⟩
  obtain ⟨w, w_is_grade_zero, w_of_EE_identity, -⟩ := ((h x u).2.2.2.2.2 F b).2
  exact (congrArg f w_of_EE_identity).trans ((mul_eq_zero_iff_right (pow_ne_zero k w_is_grade_zero)).1 ((a.wt _ _ (h x u).1 w w_is_grade_zero).trans z))

open Polynomial in
theorem power_sum_inverse {Q : Type} [Fintype Q] (x : Q → ℂ) (h : ∀ j < Fintype.card Q, ∑ q, x q ^ (j + 1) = 0) (q₀ : Q) : x q₀ = 0 := by
  classical
  obtain ⟨P, d, p⟩ : ∃ P : Polynomial ℂ, P.natDegree < Fintype.card Q ∧ ∀ q, P.eval (x q) = 0 ↔ x q ≠ x q₀ :=
    ⟨∏ q ∈ Finset.univ.filter fun q => x q ≠ x q₀, (X - C (x q)), (natDegree_prod_le _ _).trans_lt (by
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      exact Finset.card_lt_card ⟨Finset.subset_univ _, fun s => by simpa using s (Finset.mem_univ q₀)⟩), fun q => by
      simp only [eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero]
      exact ⟨fun ⟨_, a, b⟩ => b.trans_ne a, fun a => ⟨q, a, rfl⟩⟩⟩
  have e : ∑ q, P.eval (x q) * x q = 0 := by
    simp only [eval_eq_sum_range' d, Finset.sum_mul, mul_assoc, ← pow_succ]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j u => by rw [← Finset.mul_sum, h j (Finset.mem_range.1 u), mul_zero]
  rw [Finset.sum_congr rfl (g := fun q => if x q = x q₀ then P.eval (x q₀) * x q₀ else 0) fun q _ => by
    split_ifs with c
    exacts [by rw [c], by rw [(p q).2 c, zero_mul]], ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_eq_zero, mul_eq_zero] at e
  exact (e.resolve_left (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨q₀, by simp⟩))).resolve_left fun z => (p q₀).1 z rfl
theorem finite_transversal {G : Type} [Group G] {Γ₀ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ₀) :
    ∃ (Q : Type) (_ : Fintype Q) (o : Q → G), Fintype.card Q ≤ T.card ∧ (∀ q, o q ∈ Λ) ∧ ∀ μ ∈ Λ, (∃ q, o q * μ ∈ Γ₀) ∧
      ∃ π : Q ≃ Q, ∀ q, o (π q) * μ * (o q)⁻¹ ∈ Γ₀ := by
  choose t t1 t2 using fun q : Λ ⧸ Γ₀.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rwa [← show t q = t q' from congrArg Subtype.val e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this)).trans
      (QuotientGroup.out_eq' q'))
  let _ := Fintype.ofInjective _ i
  exact ⟨_, inferInstance, fun q : Λ ⧸ Γ₀.subgroupOf Λ => (q.out.1)⁻¹, (Fintype.card_le_of_injective _ i).trans_eq (Fintype.card_coe T),
    fun q => inv_mem q.out.2, fun μ u => ⟨⟨QuotientGroup.mk ⟨μ, u⟩, (QuotientGroup.eq.1
      (QuotientGroup.out_eq' (QuotientGroup.mk ⟨μ, u⟩ : Λ ⧸ Γ₀.subgroupOf Λ)) :)⟩, MulAction.toPerm (⟨μ, u⟩ : Λ), fun q => by
        rw [inv_inv, mul_assoc]
        exact (QuotientGroup.eq.1 ((QuotientGroup.out_eq' _).trans (MulAction.Quotient.mk_smul_out _ (⟨μ, u⟩ : Λ) q).symm) :)⟩⟩

theorem normal_subgroup_invariance_conclusion (lv : F.theta_abelian_variety_heights) (fr : good_tuple_structure_polynomial_representation_and_determinant_solvers.realization_and_frame_condition) : normal_subgroup_invariance := by
  rintro D Γ₀ Λ i δ V ⟨-, S, s1, s2⟩ - l1 n ⟨T, hT, hV⟩
  have property_N := fun γ (u : γ ∈ Λ) => gamma_in_level3_implies_L_property lv (l1 u)
  refine ⟨fun γ u => ⟨(· ∘ map_submodule_by_linear γ⁻¹) '' T, Set.forall_mem_image.2 fun f v => (hT f v).imp fun k a =>
    ⟨a.1, relation_conjugation_transfer (property_N _ (inv_mem u)) a.2 (n _ (inv_mem u))⟩, Set.ext fun x => ⟨?_, fun v => ⟨multiplicative_action_instance γ⁻¹ x, hV.ge ⟨group_action_preserves_subset lv (l1 (inv_mem u)) v.1,
      fun f w => (relation_vanishing_equiv lv (l1 (inv_mem u))).1 (v.2 _ ⟨f, w, rfl⟩)⟩, by simpa only [inv_inv] using action_inv_right γ⁻¹ x⟩⟩⟩,
    {p | (∃ k ≤ i ^ 2 * δ, modular_form_structure D.L D.y₀ Λ k p) ∧ ∀ x ∈ jet_universe_contains_special_set Λ V, ∀ B, matrix_factorization_of_submodule D.L D.y₀ x B → p B = 0}, fun _ => And.left,
    Set.ext fun y => ⟨fun u => ⟨u.elim fun γ ⟨a, x, b, e⟩ => e.symm ▸ group_action_preserves_subset lv (l1 a) (hV.le b).1, fun p v => v.2 y u⟩,
      fun u => by_contra fun ny => ?_⟩⟩
  · rintro ⟨x, v, rfl⟩
    exact ⟨group_action_preserves_subset lv (l1 u) (hV.le v).1, Set.forall_mem_image.2 fun f w => (relation_vanishing_equiv lv (l1 (inv_mem u))).2
      (by rw [action_inv_right]; exact (hV.le v).2 f w)⟩
  obtain ⟨Q, _, o, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩ := finite_transversal fun γ u => s2 γ (property_N γ u)
  replace one_le_I_one := one_le_I_one.trans s1
  obtain ⟨B₀, bound_iterated, k_leq_R_bound⟩ := tor fr u.1
  have : ∀ q, ∃ f ∈ T, f (map_submodule_by_linear (o q) B₀) ≠ 0 := fun q => by_contra fun z => ny ⟨_, inv_mem (one_le_two_pow_nat q), _, hV.ge
    ⟨group_action_preserves_subset lv (l1 (one_le_two_pow_nat q)) u.1, fun f w => (hT f w).elim fun k a => (relation_vanishing_equiv lv (l1 (one_le_two_pow_nat q))).1 (k_leq_R_bound _ _ _ (relation_conjugation_transfer (property_N _ (one_le_two_pow_nat q)) a.2 (n _ (one_le_two_pow_nat q)))
      (by_contra fun e => z ⟨f, w, e⟩))⟩, (action_inv_right _ y).symm⟩
  choose f f1 f2 using this
  choose k matrix_right_inverse matrix_left_inverse using fun q => hT _ (f1 q)
  obtain ⟨K, h, K1, h1, h2, h3⟩ : ∃ K h, K ≤ i * δ ∧ modular_form_structure D.L D.y₀ Γ₀ K h ∧ h B₀ ≠ 0 ∧
      ∀ x ∈ jet_universe_contains_special_set Λ V, ∀ B, matrix_factorization_of_submodule D.L D.y₀ x B → h B = 0 := by
    refine ⟨_, _, (Finset.sum_le_card_nsmul _ _ δ fun q _ => matrix_right_inverse q).trans (Nat.mul_le_mul_right δ one_le_I_one),
      relation_finset_product Finset.univ fun q => relation_conjugation_transfer (property_N _ (one_le_two_pow_nat q)) (matrix_left_inverse q) (n _ (one_le_two_pow_nat q)), (Finset.prod_apply _ _ _).trans_ne
        (Finset.prod_ne_zero_iff.2 fun q _ => f2 q), ?_⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    obtain ⟨q, c⟩ := (positive_definite_preserved_by γ a).1
    exact (relation_vanishing_equiv lv (l1 a)).1 fun B v => (Finset.prod_apply _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ q)
      ((congrArg (f q) (transitivity_of _ _ B).symm).trans (((matrix_left_inverse q).inv _ c x B v).trans ((hV.le b).2 _ (f1 q) B v))))
  obtain ⟨q₀, c⟩ := (positive_definite_preserved_by 1 (one_mem _)).1
  rw [mul_one] at c
  refine h2 ((h1.inv _ c y B₀ bound_iterated).symm.trans (power_sum_inverse (fun q => h (map_submodule_by_linear (o q) B₀)) (fun j hj => ?_) q₀))
  have a := Finset.sum_induction (s := Finset.univ) (fun q => (h ∘ map_submodule_by_linear (o q)) ^ (j + 1)) (modular_form_structure D.L D.y₀ Γ₀ (K * (j + 1)))
    (fun _ _ => relation_additive_automorphic_form_group_action_relations) relation_zero_k fun q _ => relation_power_automorphic_form_group_action_relations (relation_conjugation_transfer (property_N _ (one_le_two_pow_nat q)) h1 (n _ (one_le_two_pow_nat q))) _
  refine (Finset.sum_apply B₀ _ fun q => (h ∘ map_submodule_by_linear (o q)) ^ (j + 1)).symm.trans (u.2 _ ⟨⟨_, (Nat.mul_le_mul K1 (hj.trans_le one_le_I_one)).trans_eq
    (by ring), a.holo, a.wt, fun μ v x B w => ?_, a.bdd⟩, fun x ⟨γ, v, z, b, e⟩ B w => ?_⟩ B₀ bound_iterated)
  · obtain ⟨π, p⟩ := (positive_definite_preserved_by μ v).2
    have e : ∀ q, h (map_submodule_by_linear (o (π q)) (map_submodule_by_linear μ B)) = h (map_submodule_by_linear (o q) B) := fun q => (congrArg h (show _ = map_submodule_by_linear (o (π q) * μ * (o q)⁻¹) (map_submodule_by_linear (o q) B) by
      rw [← transitivity_of, ← transitivity_of, inv_mul_cancel_right])).trans (h1.inv _ (p q) _ _ (GL_action_preserves_form (property_N _ (one_le_two_pow_nat q)) w))
    exact (Finset.sum_apply (map_submodule_by_linear μ B) _ _).trans (((π.sum_comp fun q => h (map_submodule_by_linear (o q) (map_submodule_by_linear μ B)) ^ (j + 1)).symm.trans
      (Finset.sum_congr rfl fun q _ => congrArg (· ^ (j + 1)) (e q))).trans (Finset.sum_apply B _ fun q => (h ∘ map_submodule_by_linear (o q)) ^ (j + 1)).symm)
  · rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun q _ => (congrArg (· ^ (j + 1)) (h3 _ ⟨_, mul_mem (one_le_two_pow_nat q) v, z, b, (congrArg (multiplicative_action_instance (o q)) e).trans
      (action_composition_group_action_height_bounds_2 _ _ z).symm⟩ _ (GL_action_preserves_form (property_N _ (one_le_two_pow_nat q)) w))).trans (zero_pow j.succ_ne_zero)
end fast_growing_bounds_algebraic.B.approx_pair_polynomial_approximation_bounds_2
