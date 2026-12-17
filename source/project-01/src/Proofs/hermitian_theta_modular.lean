import Proofs.isogeny_homogeneous
import Proofs.modular_form_existence
import Proofs.period_matrix_symplectic

namespace matrix_quadratic_forms_2

open private cocycle_period_difference_identity continuous_quotient_of_scalar_multiple from Proofs.period_matrix_symplectic
open private law_implies_diophantine_condition from Proofs.root_of_unity_integral_matrix

section
open Matrix galois_stabilizer_arithmetic group_action_lifting group_action_lifting.T vanishing_ideal_cone_geometry ring_automorphism_lifting.K generic_point_structure generic_point_structure.J generic_point_structure.J.galois_orbit_integer_forms lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure
open polarization_lattice_span (prod_basis_fun_def generator_in_span_polarization_lattice_span pointwise_subset_of_family_eq bilinear_form_uniqueness)

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : field_structure_def} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {C : Type} [AddCommGroup C]
  {j : V (Fin g) →+ C} {σ : RingAut ℂ} {φ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K) →* Module.End ℤ C}

private theorem hermitian_form_theta_existence (h : galois_module_structure_galois_lattice_decomposition Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))) (u : V (Fin g) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4 → ℂ),
      H.IsHermitian ∧ (∀ a b, B a b = (subfield_bounded_by_D_w H (affine_transform Ω a) (affine_transform Ω b)).im) ∧ Continuous u ∧
      (∀ l, j l = 0 → ∀ a, u (a + l) =
        Complex.exp (Real.pi * (subfield_bounded_by_D_w H (affine_transform Ω a) (affine_transform Ω l) + subfield_bounded_by_D_w H (affine_transform Ω l) (affine_transform Ω l) / 2)) • u a) ∧
      (∀ a a', φ ⟨σ, projection_fixes_span hσ⟩ (j a) = j a' → ∃ c : ℂ, (fun b => σ (to_int_finsupp 4 Ω a b)) = c • u a') ∧ homogeneous_prime_annihilator j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.lift_equiv_from_images
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : lattice_relation_data Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := c_function_identities.mem_implies_exists_l (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (lattice_span l) = 0 ↔ ‖P.symm (P (lattice_span l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (prod_basis_fun_def g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (prod_basis_fun_def g i), map_smul, map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (generator_in_span_polarization_lattice_span i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    ((φ ⟨σ, projection_fixes_span hσ⟩).toAddMonoidHom.comp (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have extended_model {z a} : (z, a) ∈ G ↔ φ ⟨σ, projection_fixes_span hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : analytic_group_data Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (orbit_surjectivity_galois_orbit_integer_forms h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (orbit_surjectivity_galois_orbit_integer_forms h hσ a).1.elim fun a' k => ⟨P a', extended_model.2 (by rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [extended_model, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [extended_model, map_zero, map_zero, map_eq_zero_iff _ (inj _)]; rfl,
    fun x => (h.c_prime_is_valid ⟨σ, projection_fixes_span hσ⟩ x).imp fun q k => k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, fin_measurable, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := cg.product_upper_set
  let A : LinearMap.BilinForm ℝ (V (Fin g)) := LinearMap.mk₂ ℝ (fun a b => (subfield_bounded_by_D_w H (P a) (P b)).im)
    (fun _ _ _ => by simp [subfield_bounded_by_D_w, mulVec_add]) (fun _ _ _ => by simp [subfield_bounded_by_D_w, mulVec_smul])
    (fun _ _ _ => by simp [subfield_bounded_by_D_w]) fun _ _ _ => by simp [subfield_bounded_by_D_w]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := existence_of_t_and_pi 0 0 G.zero_mem
    exact (teichmuller_lift_degree_bound h.sg).ne 0 (funext fun b => by simpa [z] using congrFun hc b)
  have int : galois_orbit_integer_forms.Int j A := fun a ha b hb => (theta_function_transformation_theta_function_analytic_lattice.to_nat_primrec fin_measurable lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, ϑ ∘ P, fin_measurable.star_self_adjoint_expression, fun a b => hP ▸ rfl, fin_measurable.diff.continuous.comp P.continuous,
    fun l hl a => (congrArg ϑ (map_add P a l)).trans (hP ▸ field_extension_valuation_closure (P l) ⟨l, hl, rfl⟩ (P a)),
    fun a a' k => existence_of_t_and_pi _ a (extended_model.2 (by rw [P.symm_apply_apply, k])), integer_form_implies_compatible hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := ev_negation_identity n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha => ⟨⟨projection_fixes_span hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

private theorem scaled_theta_satisfaction (h : galois_module_structure_galois_lattice_decomposition Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) {w : V (Fin g) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4 → ℂ}
    (hw : Continuous w) (period : ∀ l, j l = 0 → ∀ a, w (a + 4 • l) = ex (16 * sym a (4 • l)) • w a)
    (k : ∀ a a', φ ⟨σ, projection_fixes_span hσ⟩ (j a) = j a' → ∃ c : ℂ, (fun b => σ (to_int_finsupp 4 Ω (4 • a) b)) = c • w (4 • a')) :
    homogeneous_prime_annihilator j φ (pointwise_subset_of_family_eq g) σ := by
  obtain ⟨H, B, u, star_self_adjoint_expression, hB, hu, q₁, q₂, pair⟩ := hermitian_form_theta_existence h hσ
  obtain ⟨P, hP⟩ := h.sg.lift_equiv_from_images
  obtain ⟨m, m₀, hm⟩ := h.ker.2
  have factor (a') : w a' ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ u a' = c • w a' := by
    obtain ⟨a', rfl⟩ : ∃ x, 4 • x = a' := ⟨_, scalar_cancel_natural four_ne_zero a'⟩
    obtain ⟨a, _, ha⟩ := (orbit_surjectivity_galois_orbit_integer_forms h hσ a').2
    obtain ⟨c, hc⟩ := k a a' ha
    obtain ⟨d, hd⟩ := q₂ (4 • a) (4 • a') (by rw [map_nsmul, map_nsmul, map_nsmul, ha])
    generalize 4 • a = a at hc hd
    have ne : (fun b => σ (to_int_finsupp 4 Ω a b)) ≠ 0 := fun z =>
      h.sg.vector_x_one_ne_zero (by decide) four_ne_zero a (funext fun b => by simpa using congrFun z b)
    have d₀ := left_ne_zero_of_smul (hd ▸ ne)
    exact ⟨right_ne_zero_of_smul (hc ▸ ne), d⁻¹ * c, mul_ne_zero (inv_ne_zero d₀) (left_ne_zero_of_smul (hc ▸ ne)),
      by rw [mul_smul, ← hc, hd, inv_smul_smul₀ d₀]⟩
  choose ne c c₀ hc using factor
  let β (l a : V (Fin g)) : ℂ := Real.pi * (subfield_bounded_by_D_w H (affine_transform Ω a) (affine_transform Ω l) + subfield_bounded_by_D_w H (affine_transform Ω l) (affine_transform Ω l) / 2) -
    Real.pi * Complex.I * (16 * sym a l)
  have hβ (l) : Continuous (β l) := by
    simp only [β, sym, subfield_bounded_by_D_w, ← hP]
    fun_prop
  have mult {l} (hl : j l = 0) (a) : c (a + 4 • l) = Complex.exp (β (4 • l) a) * c a := by
    have e := hc (a + 4 • l)
    rw [q₁ _ (by rw [map_nsmul, hl, smul_zero]), period l hl, hc, smul_smul, smul_smul] at e
    rw [Complex.exp_sub, div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact (smul_left_injective ℂ (ne _) e).symm
  refine bilinear_form_uniqueness (A := B) (A' := pointwise_subset_of_family_eq g) (mul_ne_zero four_ne_zero m₀) (fun i i' => ?_) ▸ pair
  have key := cocycle_period_difference_identity (continuous_quotient_of_scalar_multiple hu hw ne hc) c₀ (hβ _) (hβ _) (mult (hm _ (generator_in_span_polarization_lattice_span i')))
    (mult (hm _ (generator_in_span_polarization_lattice_span i)))
  rw [mul_smul, mul_smul, hB]
  generalize 4 • m • prod_basis_fun_def g i = x at key
  generalize 4 • m • prod_basis_fun_def g i' = y at key
  have zero (a : V (Fin g)) : sym 0 a = 0 ∧ subfield_bounded_by_D_w H (affine_transform Ω 0) (affine_transform Ω a) = 0 := ⟨by simp [sym], by simp [← hP, subfield_bounded_by_D_w]⟩
  simp only [β, zero, approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry (a := y) (b := x), c_function_identities.hermitian_symmetry_c_function_identities star_self_adjoint_expression (affine_transform Ω x) (affine_transform Ω y)] at key
  replace key := congrArg Complex.im key
  refine mul_left_cancel₀ Real.pi_ne_zero ?_
  change _ = Real.pi * (16 * sym x y)
  simp at key
  linarith

end

open ring_automorphism_lifting.K Matrix galois_stabilizer_spec

variable {K : field_structure_def} [NumberField K] {A B : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g q k m m' : ℕ} {F : abelian_variety_multiplicative_structure A e g}
  {F' : abelian_variety_multiplicative_structure B e g} {Y : analytic_cover_structure g q m (valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) (stabilizer_of_fixed_point (e '' K))}
  {Y' : analytic_cover_structure g q m' (valuation_ring_structure B (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) (stabilizer_of_fixed_point (e '' K))}

theorem abelian_variety_multiplicative_structure.theta_span_condition_theta_galois_modular.law_character_bound (h : F.theta_span_condition_theta_galois_modular Y) {N T E χ}
    (map : ∀ a, Y.cover.map a = F.exp (N *ᵥ affine_transform Y.cover.Ω a)) (form : F.periodicity_data Y.cover.Ω N T E) (hχ : cyclotomic_character_action χ)
    (s : stabilizer_of_intermediate_field K) : modular_polarization_relation (F.law s) (χ s) E E := by
  obtain ⟨⟨N', hN', map'⟩, mor⟩ := h
  have t : lattice_reindexing_linear_maps.finite_cover_structure.periodicity_data_structure (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) Y.cover.Ω Y.cover.map := ⟨F.dim_eq, Y.cover.symm_implies,
    ⟨fun a z => group_action_lifting.T.mem_lattice_iff_exists_index.2 (Y.cover.integral a z), q, Y.cover.ne_zero, fun l hl =>
      (group_action_lifting.T.mem_lattice_iff_exists_index.1 hl).elim fun l' k => k ▸ Y.cover.exponent l'⟩, _, F.parameter, F.exp, N',
    ⟨F.schematization_data_2.1, F.schematization_data_2.2, F.schematization_data_2.3, F.schematization_data_2.4⟩, hN', map'⟩
  obtain ⟨φ, ga, h_phi_7, key⟩ := galois_representative_exists t
  obtain ⟨σ, hσ⟩ := group_action_lifting.T.field_aut_extension_to_complex e s.1
  have fix : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, s.2 z hz]
  choose L hL using fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4 => Y.spanning_property_scaled.theta_constant_factorization (t := scaled_y0 b) fun y hy => by
    obtain ⟨l, rfl⟩ := Y.cover.integral y hy
    rw [approximation_hypotheses_valuation_definitions.eq_scaled_up, smul_smul, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_of_embed_pair_formula]
    generalize (approximation_hypotheses_valuation_definitions.up b).1 ⬝ᵥ l.2 - (approximation_hypotheses_valuation_definitions.up b).2 ⬝ᵥ l.1 = n
    exact ⟨4 * n, by push_cast; ring⟩
  have pair := scaled_theta_satisfaction ga fix (w := fun a b => ∑ i, σ (L b i) * Y.ψ i (4 • a))
    (continuous_pi fun b => continuous_finsetSum _ fun i _ => continuous_const.mul
      ((Y.spanning_property_scaled.isTheta i).1.continuous_2.comp (continuous_nsmul 4)))
    (fun l hl a => funext fun b => by
      rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← congrFun ((Y.spanning_property_scaled.isTheta i).2 l hl) (4 • a), sqrt_eight_lambda_eta, ← mul_assoc (ex _), ← approximation_hypotheses_valuation_definitions.ex_additive_law,
        smul_add, smul_smul, sym_smul_left_matrix_quadratic_forms, sym_smul_right_matrix_quadratic_forms, sym_smul_right_matrix_quadratic_forms, approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry (a := l),
        approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (t := 0) 0 (by push_cast; ring), approximation_hypotheses_valuation_definitions.ex_zero, one_mul]
      rfl)
    fun a a' ha => by
      obtain ⟨c, hc⟩ := Y.conjugate ⟨σ, generic_point_structure.J.galois_orbit_integer_forms.projection_fixes_span fix⟩ a a' (.trans (valuation_ring_structure.ext ((mor _ _).trans (h_phi_7 _ _).symm)) ha)
      refine ⟨c, funext fun b => ?_⟩
      rw [ring_automorphism_lifting.K.to_int_finsupp, hL, Nat.cast_smul_eq_nsmul, smul_smul, smul_smul, dotProduct, map_sum, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, mul_left_comm]
        exact congrArg _ (hc i)
  refine law_implies_diophantine_condition fun n => (existence_of_integral_matrix_law (T := T.toLinearMap) hχ hσ
    (fun x => (map _).trans (congrArg F.exp (form.linear x))) form.form (fun x y => ?_)
    (key σ ⟨s.1, s.2⟩ _ hσ pair) n).imp fun _ h => h.2
  rw [show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec,
    dotProduct_smul, ← form.form]
  rfl

end matrix_quadratic_forms_2
