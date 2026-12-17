import Proofs.homogeneous_poly_scaling
import Proofs.symplectic_period_matrix

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

section
open Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : intermediate_field_Q_galois_automorphisms_alg_closure} {e : alg_closure_Q →+* ℂ}
    {C : Type} [AddCommGroup C]
  {j : phase_space_pair (Fin g) →+ C} {σ : RingAut ℂ} {φ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K) →* Module.End ℤ C}

private theorem existence_of_hermitian_form_and_theta_function (h : galois_equivariance_lattice.motive_structure Ω j φ) (hσ : ∀ z ∈ K,
    σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (phase_space_pair (Fin g)))
      (u : phase_space_pair (Fin g) → pair_of_fin_functions (Fin g) 4 → ℂ),
      H.IsHermitian ∧ (∀ a b, B a b = (hermitian_form H (shifted_momentum Ω a) (shifted_momentum Ω b)).im) ∧
        Continuous u ∧
      (∀ l, j l = 0 → ∀ a, u (a + l) =
        Complex.exp (Real.pi * (hermitian_form H (shifted_momentum Ω a) (shifted_momentum Ω l) + hermitian_form
          H (shifted_momentum Ω l) (shifted_momentum Ω l) / 2)) • u a) ∧
      (∀ a a', φ ⟨σ, galois_equivariance_lattice.fixes_image_implies_in_group hσ⟩ (j a) = j a' → ∃ c : ℂ,
        (fun b => σ (gauss_sum_eval_scaled 4 Ω a b)) = c • u a') ∧ galois_equivariance_lattice.galois_compatible_bilinear_form j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.hermitian_positive_definite_diagonalization
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : full_lattice Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := mem_lattice_implies_exists (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (cast_integer_to_real_pair l) = 0 ↔ ‖P.symm (P (cast_integer_to_real_pair l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i =>
        k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (lattice_basis_vectors g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (lattice_basis_vectors g i), map_smul,
        map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (basis_vectors_in_lattice_differentiable_lattice_structure i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × phase_space_pair (Fin g)) :=
    ((φ ⟨σ, galois_equivariance_lattice.fixes_image_implies_in_group hσ⟩).toAddMonoidHom.comp
      (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have extended_model {z a} :
    (z, a) ∈ G ↔ φ ⟨σ, galois_equivariance_lattice.fixes_image_implies_in_group hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : galois_equivariance_lattice.abelian_variety_data_structure Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (galois_equivariance_lattice.galois_equiv_bidirectional h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (galois_equivariance_lattice.galois_equiv_bidirectional h hσ a).1.elim fun a' k => ⟨P a', extended_model.2 (by
      rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [extended_model, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [extended_model, map_zero, map_zero,
      map_eq_zero_iff _ (galois_equivariance_lattice.phi_injective_galois_equivariance_lattice _)]; rfl,
    fun x => (h.gaussians_is_gaussian ⟨σ, galois_equivariance_lattice.fixes_image_implies_in_group hσ⟩ x).imp fun q k =>
      k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, fin_measurable, q_bracket_bound, pm_identity, ev_negation_identity⟩ := cg.theta_function_automorphic_construction
  let A : LinearMap.BilinForm ℝ (phase_space_pair (Fin g)) :=
    LinearMap.mk₂ ℝ (fun a b => (hermitian_form H (P a) (P b)).im)
    (fun _ _ _ => by simp [hermitian_form, mulVec_add]) (fun _ _ _ => by
      simp [hermitian_form, mulVec_smul])
    (fun _ _ _ => by simp [hermitian_form]) fun _ _ _ => by simp [hermitian_form]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := pm_identity 0 0 G.zero_mem
    exact (two_four h.sg).ne 0 (funext fun b => by
      simpa [z] using congrFun hc b)
  have int : galois_equivariance_lattice.integer_valued_on_kernel j A :=
    fun a ha b hb => (theta_automorphy_condition.theta_automorphy_consequences fin_measurable lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, ϑ ∘ P, fin_measurable.is_K, fun a b => hP ▸ rfl, fin_measurable.diff.continuous.comp P.continuous,
    fun l hl a => (congrArg ϑ (map_add P a l)).trans (hP ▸ q_bracket_bound (P l) ⟨l, hl, rfl⟩ (P a)),
    fun a a' k => pm_identity _ a (extended_model.2 (by rw [P.symm_apply_apply, k])),
      galois_equivariance_lattice.existence_of_bilinear_form_under_conditions hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := ev_negation_identity n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha =>
    ⟨⟨galois_equivariance_lattice.fixes_image_implies_in_group hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

private theorem uniqueness_of_theta_function (h : galois_equivariance_lattice.motive_structure Ω j φ) (hσ : ∀ z ∈ K,
    σ (e z) = e z) {w : phase_space_pair (Fin g) → pair_of_fin_functions (Fin g) 4 → ℂ}
    (hw : Continuous w) (period : ∀ l, j l = 0 → ∀ a,
      w (a + 4 • l) = complex_exponential_factor (16 * symplectic_form_gaussian_sum_identities a (4 • l)) • w a)
    (k : ∀ a a', φ ⟨σ, galois_equivariance_lattice.fixes_image_implies_in_group hσ⟩ (j a) = j a' → ∃ c : ℂ,
      (fun b => σ (gauss_sum_eval_scaled 4 Ω (4 • a) b)) = c • w (4 • a')) :
    galois_equivariance_lattice.galois_compatible_bilinear_form j φ (scaled_bilinear_form g) σ := by
  obtain ⟨H, B, u, is_K, hB, hu, q₁, q₂, pair⟩ := existence_of_hermitian_form_and_theta_function h hσ
  obtain ⟨P, hP⟩ := h.sg.hermitian_positive_definite_diagonalization
  obtain ⟨m, m₀, hm⟩ := h.ker.2
  have factor (a') : w a' ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ u a' = c • w a' := by
    obtain ⟨a', rfl⟩ : ∃ x, 4 • x = a' := ⟨_, smul_inv_smul_cancel_matrix_quadratic_forms_2 four_ne_zero a'⟩
    obtain ⟨a, _, ha⟩ := (galois_equivariance_lattice.galois_equiv_bidirectional h hσ a').2
    obtain ⟨c, hc⟩ := k a a' ha
    obtain ⟨d, hd⟩ := q₂ (4 • a) (4 • a') (by rw [map_nsmul, map_nsmul, map_nsmul, ha])
    generalize 4 • a = a at hc hd
    have ne : (fun b => σ (gauss_sum_eval_scaled 4 Ω a b)) ≠ 0 := fun z =>
      h.sg.even_degree_nonvanishing (by decide) four_ne_zero a (funext fun b => by
        simpa using congrFun z b)
    have d₀ := left_ne_zero_of_smul (hd ▸ ne)
    exact ⟨right_ne_zero_of_smul (hc ▸ ne), d⁻¹ * c,
      mul_ne_zero (inv_ne_zero d₀) (left_ne_zero_of_smul (hc ▸ ne)),
      by rw [mul_smul, ← hc, hd, inv_smul_smul₀ d₀]⟩
  choose ne c c₀ hc using factor
  let β (l a : phase_space_pair (Fin g)) : ℂ :=
    Real.pi * (hermitian_form H (shifted_momentum Ω a) (shifted_momentum Ω l) + hermitian_form H
    (shifted_momentum Ω l) (shifted_momentum Ω l) / 2) -
    Real.pi * Complex.I * (16 * symplectic_form_gaussian_sum_identities a l)
  have hβ (l) : Continuous (β l) := by
    simp only [β, symplectic_form_gaussian_sum_identities, hermitian_form, ← hP]
    fun_prop
  have mult {l} (hl : j l = 0) (a) : c (a + 4 • l) = Complex.exp (β (4 • l) a) * c a := by
    have e := hc (a + 4 • l)
    rw [q₁ _ (by rw [map_nsmul, hl, smul_zero]), period l hl, hc, smul_smul, smul_smul] at e
    rw [Complex.exp_sub, div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact (smul_left_injective ℂ (ne _) e).symm
  refine bilinear_form_ext_from_basis (A := B) (A' :=
    scaled_bilinear_form g) (mul_ne_zero four_ne_zero m₀) (fun i i' => ?_) ▸ pair
  have key := cocycle_consistency (continuous_quotient hu hw ne hc) c₀ (hβ _) (hβ _)
    (mult (hm _ (basis_vectors_in_lattice_differentiable_lattice_structure i')))
    (mult (hm _ (basis_vectors_in_lattice_differentiable_lattice_structure i)))
  rw [mul_smul, mul_smul, hB]
  generalize 4 • m • lattice_basis_vectors g i = x at key
  generalize 4 • m • lattice_basis_vectors g i' = y at key
  have zero (a : phase_space_pair (Fin g)) :
    symplectic_form_gaussian_sum_identities 0 a = 0 ∧ hermitian_form H (shifted_momentum Ω 0) (shifted_momentum Ω a) = 0 :=
    ⟨by simp [symplectic_form_gaussian_sum_identities], by simp [← hP, hermitian_form]⟩
  simp only [β, zero, bilinear_antisymmetric (a := y) (b := x),
    hermitian_form_conjugate_symmetry_differentiable_lattice_structure_3 is_K (shifted_momentum Ω x) (shifted_momentum Ω y)] at key
  replace key := congrArg Complex.im key
  refine mul_left_cancel₀ Real.pi_ne_zero ?_
  change _ = Real.pi * (16 * symplectic_form_gaussian_sum_identities x y)
  simp at key
  linarith

end

open Matrix

variable {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {A B : proper_integral_group_obj K} {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ}
    {g q k m m' : ℕ} {F : abelian_var_structure A e g}
  {F' : abelian_var_structure B e g} {Y : covering_data_structure_matrix_quadratic_forms g q m (points_over_algebra A (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions)))
    (fixing_subgroup_galois_scheme_definitions (e '' K))}
  {Y' : covering_data_structure_matrix_quadratic_forms g q m' (points_over_algebra B (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))) (fixing_subgroup_galois_scheme_definitions (e '' K))}

theorem abelian_var_structure.theta_system.law_character_compatibility (h : F.theta_system Y) {N T E χ}
    (map : ∀ a, Y.cover.map a = F.exp (N *ᵥ shifted_momentum Y.cover.Ω a))
      (form : F.period_matrix_structure Y.cover.Ω N T E) (hχ : is_Hecke_character χ)
    (s : intermediate_field_degree_as_set_function K) : modular_polarization_relation (F.law s) (χ s) E E := by
  obtain ⟨⟨N', hN', map'⟩, mor⟩ := h
  have t : hensel_lift_transcendence.is_good_matrix_data (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) Y.cover.Ω Y.cover.map :=
    ⟨F.dim_eq, Y.cover.symmetric_implies,
    ⟨fun a z => lattice_membership_characterization_differentiable_lattice_structure.2 (Y.cover.integral a z), q, Y.cover.ne_zero, fun l hl =>
      (lattice_membership_characterization_differentiable_lattice_structure.1 hl).elim fun l' k => k ▸ Y.cover.exponent l'⟩, _, F.parameter,
        F.exp, N',
    ⟨F.schematization_data.1, F.schematization_data.2, F.schematization_data.3, F.schematization_data.4⟩, hN', map'⟩
  obtain ⟨φ, ga, h_phi_6, key⟩ := module_endomorphism_existence t
  obtain ⟨σ, hσ⟩ := extend_field_automorphism_to_complex e s.1
  have fix : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, s.2 z hz]
  choose L hL using fun b : pair_of_fin_functions (Fin g) 4 =>
    Y.span_implies_invariant.linear_dependence_from_kernel (t := scale_lattice_point b) fun y hy => by
    obtain ⟨l, rfl⟩ := Y.cover.integral y hy
    rw [canonical_rep_formula, smul_smul, bilinear_smul_left,
      bilinear_on_lattice_components]
    generalize (pair_nat_to_int_cast b).1 ⬝ᵥ l.2 - (pair_nat_to_int_cast b).2 ⬝ᵥ l.1 = n
    exact ⟨4 * n, by push_cast; ring⟩
  have pair := uniqueness_of_theta_function ga fix (w := fun a b => ∑ i, σ (L b i) * Y.ψ i (4 • a))
    (continuous_pi fun b => continuous_finsetSum _ fun i _ => continuous_const.mul
      ((Y.span_implies_invariant.isTheta i).1.gaussian_integral_continuous.comp (continuous_nsmul 4)))
    (fun l hl a => funext fun b => by
      rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← congrFun ((Y.span_implies_invariant.isTheta i).2 l hl) (4 • a), gauss_kernel_twist,
        ← mul_assoc (complex_exponential_factor _), ← is_additive_to_multiplicative,
        smul_add, smul_smul, pairing_smul_left_matrix_quadratic_forms, pairing_smul_right_matrix_quadratic_forms_2,
          pairing_smul_right_matrix_quadratic_forms_2, bilinear_antisymmetric (a := l),
        periodic_mod_two (t := 0) 0 (by push_cast; ring), complex_exp_zero, one_mul]
      rfl)
    fun a a' ha => by
      obtain ⟨c, hc⟩ :=
        Y.conjugate ⟨σ, galois_equivariance_lattice.fixes_image_implies_in_group fix⟩ a a'
        (.trans (points_over_algebra.ext ((mor _ _).trans (h_phi_6 _ _).symm)) ha)
      refine ⟨c, funext fun b => ?_⟩
      rw [gauss_sum_eval_scaled, hL, Nat.cast_smul_eq_nsmul, smul_smul, smul_smul, dotProduct, map_sum,
        Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, mul_left_comm]
        exact congrArg _ (hc i)
  refine implies_matrix_quadratic_forms_7 fun n => (matrix_congruence_existence (T := T.toLinearMap) hχ hσ
    (fun x => (map _).trans (congrArg F.exp (form.linear x))) form.form (fun x y => ?_)
    (key σ ⟨s.1, s.2⟩ _ hσ pair) n).imp fun _ h => h.2
  rw [show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from ext fun a b =>
    Int.cast_mul 16 (E a b), smul_mulVec,
    dotProduct_smul, ← form.form]
  rfl

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix MvPolynomial covering_data_structure_matrix_quadratic_forms

variable {K : intermediate_field_Q_galois_scheme_definitions} {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C]
    [AddCommGroup C']
  {Y : covering_data_structure_matrix_quadratic_forms g q m C (fixing_subgroup_galois_scheme_definitions (e '' K))} {Y' : covering_data_structure_matrix_quadratic_forms g q m' C'
    (fixing_subgroup_galois_scheme_definitions (e '' K))} {c : construction_data_structure_matrix_quadratic_forms g k m}
  {c' : construction_data_structure_matrix_quadratic_forms g k m'}

theorem construction_data_structure_matrix_quadratic_forms.paired_set_structure.symm {S} (h : c.paired_set_structure c' K q d S) :
    c'.paired_set_structure c K q d (Prod.swap ⁻¹' S) := by
  obtain ⟨⟨p, hp, z₁, z₂⟩, double, upper_range_set_is_closed, forward, backward⟩ := h
  refine ⟨⟨p.swap, hp, z₂, z₁⟩, fun p hp => ?_, fun s p hp => ?_, backward, forward⟩
  · obtain ⟨p', hp', u, v⟩ := double _ hp
    exact ⟨p'.swap, hp', v, u⟩
  · obtain ⟨p', hp', u, v⟩ := upper_range_set_is_closed s _ hp
    exact ⟨p'.swap, hp', v, u⟩

private theorem metric_from_lattice_embedding (l : indexed_function_space g k) :
    scaled_lattice_element l = ((16 * scaled_tower_exponent_bound g k : ℕ) : ℝ)⁻¹ • cast_integer_to_real_pair (pair_nat_to_int_cast l) := by
  rw [scaled_lattice_element, scaled_lattice_vector_matrix_quadratic_forms_3, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem first_vanishes_implies_second_vanishes {l : indexed_function_space g k} (h : pair_nat_to_int_cast l = 0) :
    scaled_lattice_element l = 0 := by
  rw [metric_from_lattice_embedding, h, embedding_of_zero_is_zero, smul_zero]

private theorem cover_map_doubling (k₀ : k ≠ 0) (hq : q ∣ k) {l l' : indexed_function_space g k}
    (h : ∃ t, pair_nat_to_int_cast l' = 2 • (pair_nat_to_int_cast l + (8 * k * scaled_tower_exponent_bound g k) • t)) :
    Y.cover.map (scaled_lattice_element l') = 2 • Y.cover.map (scaled_lattice_element l) := by
  obtain ⟨t, h⟩ := h
  rw [cover_map_congruence_reduction k₀ hq (x := 2 • pair_nat_to_int_cast l) (t := t) (by
    rw [h, smul_add, smul_smul]; congr 2; ring), ← map_nsmul,
    metric_from_lattice_embedding, smul_comm 2, show cast_integer_to_real_pair (2 • pair_nat_to_int_cast l) = 2 • cast_integer_to_real_pair
      (pair_nat_to_int_cast l) from map_nsmul (pair_to_module_homomorphism g) 2 _]

private theorem action_compatibility_with_cover_map (t : Y.embedding_compatibility_dense_set_cover_map e c) {σ : fixing_subgroup_galois_scheme_definitions (e '' K)}
    {s : RingAut algebraic_closure_Q_galois_scheme_definitions}
    (hs : ∀ x, σ.1 (e x) = e (s x)) {l l' : indexed_function_space g k} (h : c.perm_preserves_agreement_sets s l l') :
    Y.action σ (Y.cover.map (scaled_lattice_element l)) = Y.cover.map (scaled_lattice_element l') :=
  action_cover_map_characterization.2 ((proportional_iff_cross_product_zero (coordinate_nonzero _)).2 fun i j => by
    simp only [t.psi_eval_dense_set_cover_map, hs, ← map_mul, h i j])

private theorem is_dense_of_covered_elements {R : ℕ} (k₀ : k ≠ 0) (dvd : q * q * R.factorial ∣ k) {S : Set C}
    (h : ∀ l : indexed_function_space g k, (∃ t, pair_nat_to_int_cast l = q • t) → Y.cover.map (scaled_lattice_element l) ∈ S) :
      Y.IsDense R S := by
  intro r hr Q hQ zero a
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  have M₀ : scaled_tower_exponent_bound g k ≠ 0 := by
    unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms
    positivity
  have := NeZero.mk (mul_ne_zero (mul_ne_zero (by decide : 16 ≠ 0) k₀) M₀)
  obtain ⟨u, hu⟩ := dvd
  have hM : scaled_tower_exponent_bound g k = q * (16 * q * R.factorial * (u * tower_exponent_bound_matrix_quadratic_forms g (16 * k))) := by
    rw [scaled_tower_exponent_bound]
    nth_rw 1 [hu]
    ring
  suffices (fun x => eval (Y.ψ · x) Q) = 0 from congrFun this (16 • a)
  by_contra F₀
  obtain ⟨l, hl⟩ := (periodic_function_structure.eval (w := 1) (x := fun x i => Y.ψ i x)
    (fun i => (Y.span_implies_invariant.isTheta i).lattice_function_even_multiple) hQ).nonzero_at_lattice_point_factorial Y.cover.symmetric_implies
      (Even.mul_right (by decide) q)
    (right_ne_zero_of_mul (hM ▸ M₀)) (dvd_mul_right _ _) hr F₀
  obtain ⟨b, hb⟩ := shift_decomposition_mod_m (m := 16 * k * scaled_tower_exponent_bound g k) (q • l)
  obtain ⟨l', hl'⟩ := hb 0
  have hb : pair_nat_to_int_cast b = q • l + (16 * k * scaled_tower_exponent_bound g k) • (-l') := by
    rw [zero_add b, show pair_nat_to_int_cast (0 : indexed_function_space g k) = 0 by
      ext <;> simp [pair_nat_to_int_cast], zero_add, natCast_zsmul] at hl'
    rw [hl', smul_neg, add_neg_cancel_right]
  have := zero _ (cover_map_congruence_reduction (Y := Y) k₀ hq hb ▸ h b (hq.elim fun v boolean_component_weight =>
    ⟨l + (16 * v * scaled_tower_exponent_bound g k) • (-l'), by
    rw [hb, smul_add, smul_smul]
    nth_rw 1 [boolean_component_weight]
    congr 2
    ring⟩))
  refine hl (Eq.trans ?_ this)
  have q₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Y.cover.ne_zero
  congr 2
  funext i
  rw [psi_eval_dense_set_cover_map, show cast_integer_to_real_pair (q • l) = q • cast_integer_to_real_pair l from map_nsmul (pair_to_module_homomorphism g) q l,
    ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, scaled_lattice_vector_matrix_quadratic_forms_3, hM]
  congr 2
  push_cast
  field_simp

theorem construction_data_structure_matrix_quadratic_forms.paired_set_structure.product_density_from_components {S} (h : c.paired_set_structure c' K q d S) (v : c.good_hypotheses K n)
    (dvd : q * q * (degree_bound_formula_matrix_quadratic_forms_3 g q d).factorial ∣ k) (t : Y.embedding_compatibility_dense_set_cover_map e c) (t' : Y'.embedding_compatibility_dense_set_cover_map e c') :
    Y.good_set_structure_dense_set_cover_map Y' d ((fun p => (Y.cover.map (scaled_lattice_element p.1),
      Y'.cover.map (scaled_lattice_element p.2))) '' S) := by
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  obtain ⟨⟨o, ho, z₁, z₂⟩, double, upper_range_set_is_closed, ⟨clamped_quantized_step, G, ⟨i₀, G₀⟩, hG⟩, -⟩ := h
  refine ⟨⟨o, ho, by simp [first_vanishes_implies_second_vanishes, z₁, z₂]⟩, ?_, fun σ => ?_,
    is_dense_of_covered_elements v.ne_zero dvd fun l hl => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', u, w⟩ := double p hp
    exact ⟨p', hp', Prod.ext (cover_map_doubling v.ne_zero hq u)
      (cover_map_doubling v.ne_zero hq w)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs⟩ := automorphism_descends_to_subfield e (K := K) (σ := σ.1) fun x hx => σ.2 _ ⟨x, hx, rfl⟩
    obtain ⟨p', hp', u, w⟩ := upper_range_set_is_closed ⟨s.1, s.2⟩ p hp
    exact ⟨p', hp', Prod.ext (action_compatibility_with_cover_map t hs u).symm (action_compatibility_with_cover_map t' hs w).symm⟩
  · obtain ⟨l', hl'⟩ := clamped_quantized_step l hl
    exact ⟨_, ⟨_, hl', rfl⟩, rfl⟩
  choose Q hQ value using fun i => coefficient_function_to_homogeneous_polynomial fun μ => e (G i μ)
  have table (l i) :
    eval (Y.psi_eval_dense_set_cover_map (scaled_lattice_element l)) (Q i) = e (∑ μ, G i μ * ∏ t, c.value (μ t) l) := by
    simp only [value, t.psi_eval_dense_set_cover_map, map_sum, map_mul, map_prod]
  refine ⟨Q, hQ, ⟨i₀, ?_⟩, ?_⟩
  · rw [← first_vanishes_implies_second_vanishes z₁, table]
    simpa only [(v.zero _ z₁).1, map_ne_zero] using G₀
  rintro a a' ⟨p, hp, q⟩
  obtain ⟨κ, hκ⟩ := cover_map_equality_characterization.1 (Prod.ext_iff.1 q).1.symm
  obtain ⟨κ', hκ'⟩ := cover_map_equality_characterization.1 (Prod.ext_iff.1 q).2
  obtain ⟨u, hu⟩ := (proportional_iff_cross_product_zero (x := fun i => eval (Y.psi_eval_dense_set_cover_map (scaled_lattice_element p.1)) (Q i))
    (Y'.coordinate_nonzero (scaled_lattice_element p.2))).2 fun i j => by
      simp only [table, t'.psi_eval_dense_set_cover_map, ← map_mul, hG p hp i j]
  refine ⟨κ ^ d * (u * κ'), fun i => ?_⟩
  rw [show Y.psi_eval_dense_set_cover_map a = _ from _root_.funext hκ, homogeneous_eval_scaling_matrix_quadratic_forms_3 (hQ i), hu, hκ']
  ring

end matrix_quadratic_forms

end
