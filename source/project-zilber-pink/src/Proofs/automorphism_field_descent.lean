import Proofs.diophantine_approximation_property
import Proofs.ring_equiv_homogeneous_eval
import Proofs.growth_condition_vanishing
import Proofs.number_field_covering_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.galois_stability_and_bound_framework.homogeneous_vanishing_approximation
open Matrix almost_complex_lattice_automorphic automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.gram_matrix_invariance B.approx_pair_polynomial_approximation_bounds_2 MvPolynomial
open almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers (gamma_in_level3_implies_L_property group_action_preserves_subset action_composition_group_action_height_bounds_2 action_inv_right)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ N : Subgroup (gl_int D.n)} {M R k w r r' : ℕ} {θ : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ} {Θ : Fin r' → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ} {ζ : ℂ}
  (lv : F.theta_abelian_variety_heights) (fr : good_tuple_structure_polynomial_representation_and_determinant_solvers.realization_and_frame_condition) (theta_specialization : good_tuple_structure_polynomial_representation_and_determinant_solvers.analytic_torsor_property) (subgroup_finiteness_property_base : B.efficient_domain_existence) {Q : Type} [Fintype Q] {o : Q → gl_int D.n} (one_le_I_one : ∀ q, o q ∈ D.tag_of M)
  (one_le_two_pow_nat : ∀ μ ∈ D.tag_of M, (∃ q, o q * μ ∈ Γ) ∧ ∃ π : Q ≃ Q, ∀ q, o (π q) * μ * (o q)⁻¹ ∈ Γ)
include lv fr theta_specialization subgroup_finiteness_property_base one_le_I_one one_le_two_pow_nat in
theorem proportional_entries_from (m : presentation_data_descent_data_frobenius_lifting D.L D.y₀ θ M R ζ) (a : galois_scheme_definitions D.L D.y₀ (D.tag_of M)) (h : ∀ i, modular_form_structure D.L D.y₀ (D.tag_of M) k (θ i))
    (ch : ∀ j f, modular_form_structure D.L D.y₀ (D.tag_of M) (k * j) f → ∀ x ∈ span_membership_set D.L D.y₀ θ D.X, ∃ (e : ℕ) (P T : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ T.IsHomogeneous e ∧ eval x T ≠ 0 ∧ ∀ J B, matrix_factorization_of_submodule D.L D.y₀ J B → f B * eval (θ · B) T = eval (θ · B) P)
    (h' : ∀ i, modular_form_structure D.L D.y₀ Γ (k * w) (Θ i)) (ne : ∀ J B, matrix_factorization_of_submodule D.L D.y₀ J B → (Θ · B) ≠ 0) :
    ∃ S : Set ℂ, S.Finite ∧ ζ ∈ S ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ S, σ z = z) → ∀ J ∈ D.X, ∃ J' ∈ D.X,
      (σ ∘ ·) '' span_membership_set D.L D.y₀ θ {J} = span_membership_set D.L D.y₀ θ {J'} ∧ (σ ∘ ·) '' span_membership_set D.L D.y₀ Θ {J} = span_membership_set D.L D.y₀ Θ {J'} := by
  obtain ⟨g, hg⟩ : ∃ g : (Fin r' → Fin (Fintype.card Q + 1)) → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ, ∀ x B, g x B = ∏ q, ∑ i, ((x i).1 : ℂ) * Θ i (map_submodule_by_linear (o q) B) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, ∑ _ : Q, k * w = k * j := ⟨_, (Finset.mul_sum _ _ _).symm⟩
  have fg : ∀ x, modular_form_structure D.L D.y₀ (D.tag_of M) (k * j) (g x) := fun x => by
    have := relation_finset_product (Γ := ⊥) Finset.univ (k := fun _ => k * w) (f := fun q => ∑ i, ((x i).1 : ℂ) • (Θ i ∘ map_submodule_by_linear (o q))) fun q =>
      (modular_form_submodule ⊥ (k * w)).sum_mem fun i _ => (modular_form_submodule ⊥ _).smul_mem _ (relation_conjugation_transfer (gamma_in_level3_implies_L_property lv (one_le_I_one q)) (h' i) fun β u => by
        rw [Subgroup.mem_bot.1 u, mul_one, mul_inv_cancel]; exact one_mem _)
    rw [hj, show (∏ q, ∑ i, ((x i).1 : ℂ) • (Θ i ∘ map_submodule_by_linear (o q))) = g x from funext fun B => by simp [hg]] at this
    refine ⟨this.1, this.2, fun μ u J B v => ?_, this.4⟩
    obtain ⟨π, p⟩ := (one_le_two_pow_nat μ u).2
    show g x (map_submodule_by_linear μ B) = g x B
    rw [hg, hg, ← π.prod_comp]
    refine Finset.prod_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (Eq.trans (congrArg (Θ i) ?_)
      ((h' i).inv _ (p q) _ _ (GL_action_preserves_form (gamma_in_level3_implies_L_property lv (one_le_I_one q)) v)))
    show map_submodule_by_linear _ (map_submodule_by_linear μ B) = map_submodule_by_linear _ (map_submodule_by_linear (o q) B)
    rw [← transitivity_of, ← transitivity_of, inv_mul_cancel_right]
  choose s s1 s2 using fun x => fin lv theta_specialization subgroup_finiteness_property_base a (fun (c : {c : ℕ × MvPolynomial (Fin r) ℂ × MvPolynomial (Fin r) ℂ //
    c.2.1.IsHomogeneous (c.1 + j) ∧ c.2.2.IsHomogeneous c.1 ∧ ∀ J B, matrix_factorization_of_submodule D.L D.y₀ J B → g x B * eval (θ · B) c.2.2 = eval (θ · B) c.2.1})
      B => eval (θ · B) c.1.2.2) fun c => ⟨_, homogeneous_polynomial_eval h c.2.2.1⟩
  refine ⟨insert ζ (⋃ x, ⋃ c ∈ s x, c.1.2.1.coeff '' c.1.2.1.support ∪ c.1.2.2.coeff '' c.1.2.2.support), (Set.finite_iUnion fun x =>
    (s1 x).biUnion fun c _ => ((Finset.finite_toSet _).image _).union ((Finset.finite_toSet _).image _)).insert ζ, .inl rfl, fun σ t J u => ?_⟩
  obtain ⟨B, b, b'⟩ := tor fr u
  have bound_iterated : (θ · B) ∈ span_membership_set D.L D.y₀ θ D.X := ⟨J, u, B, b, 1, one_ne_zero, funext fun _ => (one_mul _).symm⟩
  obtain ⟨𝓔, 𝓧, -, e⟩ := m.eqn
  have ae := aeval_commutes_with_ring_equiv_automorphic_growth_and_field_descent σ (t ζ (.inl rfl)) (θ · B)
  obtain ⟨J₁, u₁, B₁, b₁, c, c0, e₁⟩ : σ ∘ (θ · B) ∈ span_membership_set D.L D.y₀ θ D.X := e.ge ⟨fun P p => (ae P).trans
    ((congrArg σ ((e.le bound_iterated).1 P p)).trans (map_zero σ)), (e.le bound_iterated).2.imp fun P p => ⟨p.1, (ae P).trans_ne ((map_ne_zero σ).2 p.2)⟩⟩
  replace e₁ : ∀ i, σ (θ i B) = c * θ i B₁ := congrFun e₁
  obtain ⟨q₀, p₀⟩ := (one_le_two_pow_nat 1 (one_mem _)).1
  rw [mul_one] at p₀
  obtain ⟨q, c', c1, c2⟩ := bounded_factorial_instance (u := fun q i => σ (Θ i (map_submodule_by_linear (o q) B))) (v := fun q i => Θ i (map_submodule_by_linear (o q) B₁)) (pow_ne_zero j c0)
    (fun q => ne _ _ (GL_action_preserves_form (gamma_in_level3_implies_L_property lv (one_le_I_one q)) b₁)) (fun x => by
      obtain ⟨d, y, z⟩ : ∃ d ∈ s x, eval (θ · B) d.1.2.2 ≠ 0 := by_contra fun n =>
        let ⟨e, P, T, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := ch j _ (fg x) _ bound_iterated
        two_pow_le_ack_three (s2 x J u (fun d y => b' _ _ _ (homogeneous_polynomial_eval h d.2.2.1) (by_contra fun z => n ⟨d, y, z⟩)) ⟨(e, P, T), p1, p2, pow_four_le_two_pow⟩ B b)
      have matrix_right_inverse := ring_equiv_eval_homogeneous_scaling σ d.2.1 (fun μ v => t _ (.inr (Set.mem_iUnion.2 ⟨x, Set.mem_biUnion y (.inl ⟨μ, v, rfl⟩)⟩))) e₁
      have matrix_left_inverse := ring_equiv_eval_homogeneous_scaling σ d.2.2.1 (fun μ v => t _ (.inr (Set.mem_iUnion.2 ⟨x, Set.mem_biUnion y (.inr ⟨μ, v, rfl⟩)⟩))) e₁
      rw [← d.2.2.2 J B b, ← d.2.2.2 J₁ B₁ b₁, map_mul] at matrix_right_inverse
      have : σ (g x B) = c ^ j * g x B₁ := mul_right_cancel₀ ((map_ne_zero σ).2 z) (by rw [matrix_right_inverse, matrix_left_inverse]; ring)
      simpa only [hg, map_prod, map_sum, map_mul, map_natCast] using this) q₀
  have b₂ := GL_action_preserves_form (gamma_in_level3_implies_L_property lv (one_le_I_one q)) b₁
  exact ⟨_, b₂.1, exists_compact_containing_distributions fr h σ b b₂ c0 fun i => (e₁ i).trans (congrArg (c * ·) ((h i).inv _ (one_le_I_one q) _ _ b₁).symm),
    exists_compact_containing_distributions fr h' σ b b₂ c1 fun i => (congrArg σ ((h' i).inv _ p₀ _ _ b)).symm.trans (c2 i)⟩
include lv theta_specialization subgroup_finiteness_property_base one_le_I_one in
theorem existence_of_quadratic_form (a : galois_scheme_definitions D.L D.y₀ Γ) (a' : galois_scheme_definitions D.L D.y₀ N) (l : N ≤ Γ) (n : ∀ γ ∈ D.tag_of M, ∀ β ∈ N, γ * β * γ⁻¹ ∈ Γ) :
    ∃ S : Set {p : ℕ × (period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ) // modular_form_structure D.L D.y₀ Γ p.1 p.2}, S.Finite ∧ ∀ q, ∀ J ∈ D.X, (∀ p ∈ S, ∀ B, matrix_factorization_of_submodule D.L D.y₀ J B →
      p.1.2 (map_submodule_by_linear (o q) B) ^ (k + 1) = p.1.2 B ^ (k + 1)) → ∃ γ ∈ Γ, multiplicative_action_instance (o q) J = multiplicative_action_instance γ J := by
  choose s s1 s2 using fun q => fin lv theta_specialization subgroup_finiteness_property_base a' (fun p : {p : ℕ × (period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ) // modular_form_structure D.L D.y₀ Γ p.1 p.2} =>
    (p.1.2 ∘ map_submodule_by_linear (o q)) ^ (k + 1) - p.1.2 ^ (k + 1)) fun p => ⟨_, (modular_form_submodule N _).sub_mem (relation_power_automorphic_form_group_action_relations (relation_conjugation_transfer (gamma_in_level3_implies_L_property lv (one_le_I_one q)) p.2 (n _ (one_le_I_one q))) _)
      (relation_power_automorphic_form_group_action_relations (f_eval_valuation_le_one l p.2) _)⟩
  refine ⟨_, Set.finite_iUnion s1, fun q J u h => ?_⟩
  obtain ⟨T, t, e⟩ := ((subgroup_finiteness_property_base D Γ a).2.1 J u).1
  refine e.ge ⟨group_action_preserves_subset lv (one_le_I_one q) u, fun f v => (relation_vanishing_equiv lv (good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv (gamma_in_level3_implies_L_property lv (one_le_I_one q)))).1 fun B b => ?_⟩
  obtain ⟨j, x⟩ := t f v
  have : f (map_submodule_by_linear (o q) B) ^ (k + 1) - f B ^ (k + 1) = 0 :=
    s2 q J u (fun p y B b => sub_eq_zero.2 (h p (Set.mem_iUnion.2 ⟨q, y⟩) B b)) ⟨(j, f), x⟩ B b
  simpa [(e.le ⟨1, one_mem _, (good_tuple_structure_polynomial_representation_and_determinant_solvers.gl_rep_one J).symm⟩).2 f v B b] using this
include lv fr theta_specialization subgroup_finiteness_property_base
theorem existence_of_intermediate_field_with_properties (fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) (M0 : 0 < M) (m : presentation_data_descent_data_frobenius_lifting D.L D.y₀ θ M R ζ) (a : galois_scheme_definitions D.L D.y₀ Γ) {V} (cl : ring_like_structure_on_relation D.L D.y₀ Γ V) :
    ∃ (s r' : ℕ) (Θ : Fin r' → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ) (δ d : ℕ) (K : IntermediateField ℚ ℂ),
      graded_finite_generation d K ∧ ζ ∈ K ∧ group_action_separation_structure D.L D.y₀ θ (Γ ⊓ D.tag_of M) Θ K s ∧ polynomially_defined_subset D.L D.y₀ Θ K δ V := by
  obtain ⟨T, t, rfl⟩ := cl
  obtain ⟨g1, Λ, le, f1, -, nm⟩ := (fintype_index D).2 Γ a
  have f2 := (fintype_index D).1 M M0
  have l_fixes_vector_c : ((Λ ⊓ D.tag_of M).subgroupOf (D.tag_of 1)).FiniteIndex := by
    have := f1.2
    have := f2.2
    exact inferInstanceAs (Λ.subgroupOf (D.tag_of 1) ⊓ (D.tag_of M).subgroupOf (D.tag_of 1)).FiniteIndex
  have p_adic_prime_nonzero := inf_le_inf_right (D.tag_of M) le
  have a0 := ratio_of_values_A1 lv p_adic_prime_nonzero (inf_le_right.trans f2.1) l_fixes_vector_c
  obtain ⟨T₀, t1, t2⟩ := a0.2
  obtain ⟨Q, _, o, -, one_le_I_one, one_le_two_pow_nat⟩ := finite_transversal (Λ := D.tag_of M) (T := t1.toFinset) fun γ u => (t2 γ (gamma_in_level3_implies_L_property lv u)).imp fun _ v => ⟨t1.mem_toFinset.2 v.1, v.2⟩
  obtain ⟨k, kappa_injective, -, h, ch⟩ := m.form
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero kappa_injective.ne'
  replace h : ∀ i, modular_form_structure D.L D.y₀ (D.tag_of M) (k + 1) (θ i) := h
  obtain ⟨S, s1, s2⟩ := existence_of_quadratic_form (k := k) lv theta_specialization subgroup_finiteness_property_base one_le_I_one a0 (ratio_of_values_A1 lv le_rfl (inf_le_right.trans f2.1) l_fixes_vector_c) p_adic_prime_nonzero fun γ u β v =>
    ⟨le (nm γ (f2.1 u) β v.1), (D.tag_of M).mul_mem ((D.tag_of M).mul_mem u v.2) ((D.tag_of M).inv_mem u)⟩
  obtain ⟨S', cancellation_mod_three, existence_bound_nat_param⟩ := fin lv theta_specialization subgroup_finiteness_property_base a (fun f : T => f.1) fun f => t f f.2
  choose w hw using fun f : T => t f f.2
  have := s1.fintype
  have := cancellation_mod_three.fintype
  obtain ⟨φ, c, p0, p1, p2, two_pow_le_ack_three⟩ : ∃ (φ : Fin r ⊕ S ⊕ S' → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ) (c : _ → ℕ), (∀ a, modular_form_structure D.L D.y₀ (Γ ⊓ D.tag_of M) ((k + 1) * c a) (φ a)) ∧
      (∀ i, φ (.inl i) = θ i ∧ c (.inl i) = 1) ∧ (∀ p B, φ (.inr (.inl p)) B = p.1.1.2 B ^ (k + 1)) ∧
        ∀ f B, φ (.inr (.inr f)) B = f.1.1 B ^ (k + 1) :=
    ⟨Sum.elim θ (Sum.elim (fun p => p.1.1.2 ^ (k + 1)) fun f => f.1.1 ^ (k + 1)), Sum.elim 1 (Sum.elim (fun p => p.1.1.1) fun f => w f.1),
      fun a => by
        rw [mul_comm]
        rcases a with i | p | f
        exacts [(congrArg (modular_form_structure _ _ _ · (θ i)) (one_mul _)).mpr (f_eval_valuation_le_one inf_le_right (h i)), relation_power_automorphic_form_group_action_relations p.1.2 _, relation_power_automorphic_form_group_action_relations (f_eval_valuation_le_one inf_le_left (hw f.1)) _],
      fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, ∀ a, c a ≤ W := ⟨_, fun a => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)⟩
  have e := Fintype.equivFin ((Fin r ⊕ S ⊕ S') × Fin r)
  obtain ⟨Θ, h', q_bracket_bound⟩ : ∃ Θ : Fin _ → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ, (∀ i, modular_form_structure D.L D.y₀ (Γ ⊓ D.tag_of M) ((k + 1) * W) (Θ i)) ∧
      ∀ a j B, Θ (e (a, j)) B = φ a B * θ j B ^ (W - c a) :=
    ⟨fun i => φ (e.symm i).1 * θ (e.symm i).2 ^ (W - c (e.symm i).1), fun i => by
      have := generating_mul (p0 (e.symm i).1) (relation_power_automorphic_form_group_action_relations (f_eval_valuation_le_one inf_le_right (h (e.symm i).2)) (W - c (e.symm i).1))
      rwa [← mul_add, Nat.add_sub_cancel' (hW _)] at this, fun a j B => by simp⟩
  have nz : ∀ J B, matrix_factorization_of_submodule D.L D.y₀ J B → ∃ j, θ j B ≠ 0 := fun J B b => by_contra fun z =>
    m.ne ⟨J, b.1, B, b, 1, one_ne_zero, funext fun j => ((one_mul _).trans (by_contra fun y => z ⟨j, y⟩)).symm⟩
  obtain ⟨Z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := proportional_entries_from lv fr theta_specialization subgroup_finiteness_property_base one_le_I_one one_le_two_pow_nat m (ratio_of_values_A1 lv le_rfl f2.1 f2.2) h ch h' fun J B b z => (nz J B b).elim fun j y =>
    mul_ne_zero ((congrFun (p1 j).1 B).trans_ne y) (pow_ne_zero _ y) ((q_bracket_bound (.inl j) j B).symm.trans (congrFun z _))
  obtain ⟨d, K, matrix_right_inverse, matrix_left_inverse⟩ := analytic_homogeneous_polynomial_framework.number_field_extensions_and_covering.finite_set_in_number_field_number_field_extensions_and_covering integer_matrix_one.toFinset
  refine ⟨_, _, Θ, 1, d, K, matrix_right_inverse, matrix_left_inverse ζ (integer_matrix_one.mem_toFinset.2 total_scale), ⟨⟨_, le_rfl, h'⟩, fun J u J' u' v => ?_, fun σ x =>
    power_p_minus_one_in_closure σ fun z y => x z (matrix_left_inverse z (integer_matrix_one.mem_toFinset.2 y))⟩, Set.range fun p : S' × Fin r => X (e (.inr (.inr p.1), p.2)),
      Set.forall_mem_range.2 fun p => ⟨by simp, fun μ => by rw [MvPolynomial.X, coeff_monomial]; split_ifs; exacts [one_mem K, zero_mem K]⟩,
        Set.ext fun J => and_congr_right fun u => ⟨fun x => Set.forall_mem_range.2 fun p => ?_, fun x f y => existence_bound_nat_param J u (fun f y B b => ?_) ⟨f, y⟩⟩⟩
  · have pa : ∀ B B', matrix_factorization_of_submodule D.L D.y₀ J B → matrix_factorization_of_submodule D.L D.y₀ J' B' → ∃ s : ℂ, s ≠ 0 ∧
        ∀ a j, φ a B' * θ j B' ^ (W - c a) = s * (φ a B * θ j B ^ (W - c a)) := fun B B' b b' =>
      ((fderiv_scalar_mul_analytic fr h' b).1 (v.ge ((fderiv_scalar_mul_analytic fr h' b').2 ⟨1, one_ne_zero, rfl⟩))).imp fun s x => ⟨x.1, fun a j => by
        simpa only [q_bracket_bound, one_mul] using congrFun x.2 (e (a, j))⟩
    obtain ⟨B, b, -⟩ := tor fr u
    obtain ⟨B', b', -⟩ := tor fr u'
    obtain ⟨s, s0, x⟩ := pa B B' b b'
    obtain ⟨j, y⟩ := nz J' B' b'
    replace x : ∀ i, θ i B' = s * θ j B ^ (W - 1) / θ j B' ^ (W - 1) * θ i B := fun i => by
      have := x (.inl i) j
      rw [(p1 i).1, (p1 i).2] at this
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ y), this]; ring
    obtain ⟨γ, g, rfl⟩ := m.sep J u J' u' ((exists_compact_containing_distributions fr h (.refl ℂ) b' b (left_ne_zero_of_mul ((x j).symm.trans_ne y)) x).symm.trans
      (Set.image_id _))
    replace g : γ ∈ D.tag_of M := g
    obtain ⟨q, i⟩ := (one_le_two_pow_nat _ (inv_mem g)).1
    obtain ⟨β, i', z⟩ := s2 q J u fun p y B b => by
      have b' := GL_action_preserves_form (gamma_in_level3_implies_L_property lv g) b
      obtain ⟨s, -, x⟩ := pa B (map_submodule_by_linear γ B) b b'
      obtain ⟨j, y'⟩ := nz J B b
      have inv_apply_2 : θ j (map_submodule_by_linear γ B) = θ j B := (h j).inv γ g _ _ b
      have x1 := x (.inl j) j
      have c0_prime_bound := x (.inr (.inl ⟨p, y⟩)) j
      rw [(p1 j).1, inv_apply_2, right_eq_mul₀ (mul_ne_zero y' (pow_ne_zero _ y'))] at x1
      rw [x1, inv_apply_2, one_mul, mul_left_inj' (pow_ne_zero _ y'), p2, p2] at c0_prime_bound
      refine Eq.trans ?_ c0_prime_bound
      rw [← inv_mul_cancel_right (o q) γ, transitivity_of]
      exact congrArg (· ^ (k + 1)) (p.2.inv _ i _ _ b')
    exact ⟨_, mul_mem (inv_mem i) i', by rw [action_composition_group_action_height_bounds_2, ← z, ← action_composition_group_action_height_bounds_2, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩
  · rintro _ ⟨_, rfl, B, b, s, -, rfl⟩
    rw [eval_X, q_bracket_bound, two_pow_le_ack_three, x _ p.1.1.2 B b, zero_pow k.succ_ne_zero, zero_mul, mul_zero]
  · obtain ⟨j, y'⟩ := nz J B b
    simpa [q_bracket_bound, two_pow_le_ack_three, y'] using x _ ⟨(⟨f, y⟩, j), rfl⟩ _ ⟨J, rfl, B, b, 1, one_ne_zero, rfl⟩
theorem field_intersection_descent_property_holds (fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) : locally_factorable := fun n L J₀ _ _ h₀ _ M0 _ _ _ _ _ m _ a _ cl =>
  existence_of_intermediate_field_with_properties (D := ⟨n, L, J₀, h₀⟩) lv fr theta_specialization subgroup_finiteness_property_base fintype_index M0 m a cl
end fast_growing_bounds_algebraic.galois_stability_and_bound_framework.homogeneous_vanishing_approximation
