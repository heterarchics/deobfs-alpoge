import Proofs.alg_indep_matroid_closure
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.W
open MvPolynomial IntermediateField E291425 height_chain_conjectures.approximation_germ_main
open reduction_valuation_roth (ratio_in_field sqrt_eight_lambda_eta witt_ideal)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x y : Fin 3 → Ω} {f : homogeneous_injective_system κ 2} {q q' A : hermitian_complex_structure Ω 2} {b : ℕ} {s : Set Ω} {u : Ω}

theorem term_zero_x {G G' : hermitian_complex_structure Ω 2} (d : G ∣ G') (e : eval y G = 0) : eval y G' = 0 := zero_dvd_iff.1 (e ▸ _root_.map_dvd (eval y) d)
theorem finite_divisors_of_nonzero {G : hermitian_complex_structure Ω 2} (h : G ≠ 0) : {a : Associates (hermitian_complex_structure Ω 2) | a ∣ Associates.mk G}.Finite := by
  haveI := UniqueFactorizationMonoid.fintypeSubtypeDvd _ (Associates.mk_ne_zero.2 h)
  exact Finite.of_fintype {a // a ∣ Associates.mk G}
theorem automorphism_action_composition (σ τ : Ω →ₐ[κ] Ω) (q : hermitian_complex_structure Ω 2) : map_subst_x σ (map_subst_x τ q) = map_subst_x (σ * τ) q := MvPolynomial.map_map _ _ _
theorem automorphism_preserves_coeff_ratios (σ : Ω →ₐ[κ] Ω) (q : hermitian_complex_structure Ω 2) (α β) : (map_subst_x σ q).coeff α / (map_subst_x σ q).coeff β = σ (q.coeff α / q.coeff β) := by
  rw [coeff_map, coeff_map, map_div₀]; rfl
theorem is_eigenform_under_fixing_subgroup.dvd_eventually (h : is_eigenform_under_fixing_subgroup κ s A) (σ : Ω →ₐ[κ] Ω) (e : ∀ a ∈ s, σ a = a) : Associated (map_subst_x σ A) A := by
  obtain ⟨c, c0, d⟩ := h σ e
  exact d ▸ associated_unit_mul_left _ _ (c0.isUnit.map C)
theorem is_eigenform_under_fixing_subgroup.up (h : is_eigenform_under_fixing_subgroup κ s A) (f : homogeneous_injective_system κ 2) : is_eigenform_under_fixing_subgroup κ s (up Ω f A) := fun σ e => (h σ e).imp fun c h =>
  ⟨h.1, by rw [mv_map_commutes_with_up, h.2, map_mul, algHom_C, algebraMap_eq]⟩
theorem matrix_log_norm_field_embedding (s : Set Ω) (A : hermitian_complex_structure κ 2) : is_eigenform_under_fixing_subgroup κ s (MvPolynomial.map (algebraMap κ Ω) A) := fun σ _ =>
  ⟨1, one_ne_zero, by rw [MvPolynomial.map_map, AlgHom.comp_algebraMap, map_one, one_mul]⟩
theorem graded_component_homomorphism_compat (σ : Ω →ₐ[κ] Ω) (f : homogeneous_injective_system κ 2) (y : Fin 3 → Ω) : σ ∘ f.primrec_fst_of_tuple y = f.primrec_fst_of_tuple (σ ∘ y) :=
  funext fun _ => comp_aeval_apply _ _ _
theorem alg_hom_maps_zero_set (σ : Ω →ₐ[κ] Ω) {a : Ω} (h : a ∈ epsilon_closure κ {u}) : σ a ∈ epsilon_closure κ {σ u} := by
  rw [mem_closure_iff_algebraic, ← Set.image_singleton, ← adjoin_map]
  exact (mem_closure_iff_algebraic.1 h).ringHom_of_comp_eq (equivMap _ σ) σ (equivMap _ σ).injective (by ext; rfl)
theorem alg_hom_maps_zero_set_subset (σ : Ω →ₐ[κ] Ω) (h : eval_tuple q ⊆ epsilon_closure κ {u}) : eval_tuple (map_subst_x σ q) ⊆ epsilon_closure κ {σ u} := by
  rintro _ ⟨α, β, rfl⟩
  rw [automorphism_preserves_coeff_ratios]
  exact alg_hom_maps_zero_set σ (h ⟨α, β, rfl⟩)
theorem zero_set_degree2_finite (q : hermitian_complex_structure Ω 2) : (eval_tuple q).Finite := by
  classical
  have h : ∀ α, q.coeff α ∈ insert 0 (q.coeffs : Set Ω) := fun α => (em _).imp_right (coeff_mem_coeffs α)
  exact ((q.coeffs.finite_toSet.insert 0).image2 (· / ·) (q.coeffs.finite_toSet.insert 0)).subset
    fun _ ⟨α, β, e⟩ => ⟨_, h α, _, h β, e.symm⟩
theorem alg_indep_not_in_zero_set (h : AlgebraicIndependent κ x) : x 0 ∉ epsilon_closure κ (ratio_in_field x) := fun c => by
  have n := (nonvanishing_on_nonzero_polys.alg_indep_implies_nonvanishing h).map_ne_zero_2 0
  have := (Matroid.Indep.encard_le_eRk_of_subset (M := AlgebraicIndependent.matroid κ Ω) h.to_subtype_range (by
    rintro _ ⟨i, rfl⟩
    exact limit_height_le_a (normalized_family_in_closure n) (mul_div_cancel₀ (x i) n ▸ mem_closure_iff_algebraic.2 ((mem_closure_iff_algebraic.1 c).mul (mem_closure_iff_algebraic.1 (subset_alg_indep_closure _ ⟨i, 0, rfl⟩)))))).trans
    ((Matroid.eRk_closure_eq _ _).trans_le ((Matroid.eRk_le_encard _ _).trans (Set.encard_insert_le _ _)))
  rw [h.injective.encard_range, Set.encard_singleton, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact absurd this (by decide)
theorem coprime_decomposition_bound_proved {M : Type} [Field M] [Algebra M Ω] {t : Ω} (ht : Transcendental M t) (y : Fin 3 → M) (P : hermitian_complex_structure M 2)
    (h : aeval (t • algebraMap M Ω ∘ y) P = 0) (n : ℕ) : eval y (homogeneousComponent n P) = 0 := by
  rw [← grading_map_coeff_equals_homogeneous_component, ← Polynomial.coeff_map, _root_.transcendental_iff.1 ht ((grading_algebra_map P).map (eval y)), Polynomial.coeff_zero]
  rw [← h]
  clear h
  induction P using MvPolynomial.induction_on with
  | C a => simp [grading_algebra_map]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, Polynomial.map_mul, hp]; simp [grading_algebra_map]; exact .inl (mul_comm _ _)
theorem surjective_theta_preimage {H T : Type} (c : H → T) (fin : (Set.range c).Finite) (θ : H → H) (h : ∀ a b, c (θ a) = c (θ b) → c a = c b)
    (b : H) : ∃ a, c (θ a) = c b := by
  haveI := fin.to_subtype
  obtain ⟨a, e⟩ := Finite.surjective_of_injective (f := fun t : Set.range c => ⟨c (θ t.2.choose), _, rfl⟩) (fun t t' e =>
    Subtype.ext (t.2.choose_spec.symm.trans ((h _ _ (congrArg Subtype.val e)).trans t'.2.choose_spec))) ⟨_, b, rfl⟩
  exact ⟨_, congrArg Subtype.val e⟩

variable [CharZero κ] [IsAlgClosed Ω]
theorem factorization_into_roots {G : hermitian_complex_structure Ω 2} (h : G ≠ 0) (d : ∀ σ : Ω →ₐ[κ] Ω, Function.Bijective σ → (∀ a ∈ s, σ a = a) → map_subst_x σ q ∣ G) :
    eval_tuple q ⊆ epsilon_closure κ s := by
  rintro _ ⟨α, β, rfl⟩
  refine mem_closure_iff_algebraic.2 (finite_orbit_implies_algebraic_algebraic_independence_closure (((finite_divisors_of_nonzero h).image fun a => (Quot.out a).coeff α / (Quot.out a).coeff β).subset ?_))
  rintro _ ⟨σ, rfl⟩
  exact ⟨_, Associates.mk_dvd_mk.2 (d (σ.restrictScalars κ).toAlgHom σ.bijective fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩),
    (linear_map_on_scalar_map (Associates.mk_eq_mk_iff_associated.1 (Quot.out_eq _).symm) α β).trans (automorphism_preserves_coeff_ratios _ q α β)⟩
theorem prime_pull_divisibility (hq : Prime q) (h : complex_structure_matrix q) (hA : complex_structure_matrix A) (hs : is_eigenform_under_fixing_subgroup κ s q) (hs' : is_eigenform_under_fixing_subgroup κ s A) (e : eval y q = 0) (e' : eval y A = 0)
    (n : ¬ ratio_in_field y ⊆ epsilon_closure κ s) : q ∣ A := by_contra fun c => n (double_commutator_map s h hA (hq.irreducible.isRelPrime_iff_not_dvd.2 c) hs hs' e e')
omit [CharZero κ] in
theorem span_single (hq : Prime q) (h : complex_structure_matrix q) {t : Ω} (ht : t ∉ epsilon_closure κ s) : ∃ y, eval y q = 0 ∧ ¬ ratio_in_field y ⊆ epsilon_closure κ s := by
  have d : 0 < q.totalDegree := Nat.pos_of_ne_zero fun e => hq.not_unit (by
    rw [totalDegree_eq_zero_iff_eq_C.1 e] at hq ⊢
    exact (Ne.isUnit fun c => hq.ne_zero (by rw [c, map_zero])).map C)
  have l : ((∑ i : Fin 3, C (t ^ i.1) * X i : hermitian_complex_structure Ω 2) ^ q.totalDegree).IsHomogeneous q.totalDegree := by
    simpa only [one_mul] using (IsHomogeneous.sum Finset.univ _ _ fun (i : Fin 3) _ => (isHomogeneous_X Ω i).C_mul (t ^ i.1)).pow q.totalDegree
  by_contra! c
  generalize hp : (∑ i : Fin 3, C (t ^ i.1) * X i : hermitian_complex_structure Ω 2) ^ q.totalDegree = p at l
  refine absurd (X_injective (homogeneous_injective_system.pull_map_injective ⟨![q, p, p], _, d, fun i => by fin_cases i; exacts [h.2, l, l], fun y e =>
    funext fun j => by_contra fun n => ht (limit_height_le_a (c y (e 0)) (mem_closure_iff_algebraic.2 ⟨∑ i : Fin 3, Polynomial.monomial i.1
      ⟨y i / y j, subset_adjoin _ _ ⟨i, j, rfl⟩⟩, fun z => n ?_, ?_⟩))⟩
    ((bind₁_X_right ![q, p, p] 1).trans (bind₁_X_right ![q, p, p] 2).symm))) (show (1 : Fin 3) ≠ 2 by decide)
  · simpa [Polynomial.coeff_monomial, Fin.val_inj, Subtype.ext_iff] using congrArg (·.coeff j.1) z
  · have := pow_eq_zero_iff d.ne' |>.1 ((map_pow _ _ _).symm.trans ((congrArg (eval y) hp).trans (e 1)))
    simp only [map_sum, map_mul, eval_C, eval_X, Polynomial.aeval_monomial] at this ⊢
    rw [← zero_div (y j), ← this, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (mul_div_assoc _ _ _).symm
variable [IsAlgClosed κ]
omit [CharZero κ] [IsAlgClosed Ω] in
theorem const (h : complex_structure_matrix q) (c : eval_tuple q ⊆ epsilon_closure κ ∅) : ∃ A : hermitian_complex_structure κ 2, complex_structure_matrix A ∧ Associated (MvPolynomial.map (algebraMap κ Ω) A) q := by
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 h.1
  obtain ⟨A, e⟩ : C (q.coeff β)⁻¹ * q ∈ Set.range (MvPolynomial.map (algebraMap κ Ω)) := mem_range_map_iff_coeffs_subset.2 fun a ha => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
    rw [coeff_C_mul, ← div_eq_inv_mul]
    exact minpoly.mem_range_of_degree_eq_one κ _ (IsAlgClosed.degree_eq_one_of_irreducible κ
      (minpoly.irreducible (alg_indep_closure_empty_iff_algebraic.1 (c ⟨α, β, rfl⟩)).isIntegral))
  have a : Associated (MvPolynomial.map (algebraMap κ Ω) A) q := e ▸ associated_unit_mul_left _ _ ((inv_ne_zero hβ).isUnit.map C)
  exact ⟨A, (complex_structure_matrix.is_nonzero_homogeneous_intro (.of_map (algebraMap κ Ω).injective (h.val_aeval_dvd a.dvd).2) fun z =>
    a.ne_zero_iff.2 h.1 (by rw [z, map_zero])).1, a⟩
omit [IsAlgClosed κ] in
theorem nonconstant_zero_set_transcendental (hq : Prime q) (h : complex_structure_matrix q) (c : ¬ eval_tuple q ⊆ epsilon_closure κ ∅) (e : eval y q = 0) (n : ¬ ratio_in_field y ⊆ epsilon_closure κ (eval_tuple q)) : nonvanishing_on_nonzero_polys κ y :=
  fun A a z => c (factorization_into_roots (alg_hom_congruence _ a).1.1 fun σ _ k => (_root_.map_dvd (map_subst_x σ) (prime_pull_divisibility hq h (alg_hom_congruence _ a).1 (eigenform_of_q_under_fixing_set h.1 subset_rfl)
    (matrix_log_norm_field_embedding _ A) e ((eval_map _ _ _).trans z) n)).trans ((matrix_log_norm_field_embedding ∅ A).dvd_eventually σ k).dvd)
theorem braid_vector (h : nonvanishing_on_nonzero_polys κ x) {p p' : hermitian_complex_structure Ω 2} (hp : Prime p) (hp' : Prime p') (e : eval x p = 0) (e' : eval x p' = 0) (hq : Prime q)
    (scale_integer_matrix : complex_structure_matrix q) (hu : eval_tuple q ⊆ epsilon_closure κ {u}) (d : p ∣ up Ω f q) (d' : p' ∣ up Ω f q) : Associated p p' := by_contra fun n => by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  obtain ⟨r, hr⟩ := (hp.irreducible.isRelPrime_iff_not_dvd.2 fun c => n (hp.associated_of_dvd hp' c)).mul_dvd d d'
  obtain ⟨c, hc⟩ := prime_not_divides_own_partial_derivative hq hq.squarefree dvd_rfl
  have j := h.to_matrix f
  rw [homogeneous_injective_system.to_matrix, RingHom.map_det] at j
  have g := Matrix.eq_zero_of_vecMul_eq_zero j (v := fun i => eval (f.primrec_fst_of_tuple x) (pderiv i q)) (funext fun i => by
    have := congrArg (eval x) ((span_2 Ω f).pderiv_pull q i)
    rw [show (span_2 Ω f).pull = up Ω f from rfl, hr] at this
    simpa [e, e', up_eval_identity, Matrix.vecMul, dotProduct, Derivation.leibniz] using this.symm)
  exact hc (prime_pull_divisibility (s := eval_tuple q) hq scale_integer_matrix (complex_structure_matrix.is_nonzero_homogeneous_intro scale_integer_matrix.2.pderiv fun z => hc (z ▸ dvd_zero q)).1 (eigenform_of_q_under_fixing_set scale_integer_matrix.1 subset_rfl)
    (fun σ k => (fixed_coefficients_implies_scalar_multiple σ scale_integer_matrix.1 k).imp fun c h => ⟨h.1, by rw [← pderiv_map, h.2, pderiv_C_mul]⟩)
    (up_eval_identity f x q ▸ term_zero_x d e) (congrFun g c) fun k => (h.primrec_fst_of_tuple f).nonvanishing_not_in_single_chart u (k.trans (limit_height_le_a hu)))

theorem zero_set_subset_alg_indep (d2 : 2 ≤ f.d) (h : nonvanishing_on_nonzero_polys κ x) (m : divisibility_condition_construction_data f b q) (e : eval x q = 0) : eval_tuple q ⊆ epsilon_closure κ (ratio_in_field x) := by
  obtain ⟨G, g_at_base, g⟩ := existence_of_common_multiple d2 b (h.smul (inv_ne_zero (h.map_ne_zero_2 0)))
  refine factorization_into_roots g_at_base fun σ a k => g _ (bijective_map_preserves a m) ?_
  rw [show (x 0)⁻¹ • x = σ ∘ ((x 0)⁻¹ • x) from funext fun i => (k _ ⟨i, 0, (div_eq_inv_mul _ _).symm⟩).symm, eval_commutes_with_twisted_form,
    show eval ((x 0)⁻¹ • x) q = 0 from (aeval_smul_homogeneous_valuation_ring_hom_properties_8 m.2.1.2 _ _).trans (mul_eq_zero_of_right _ e), map_zero]
omit [CharZero κ] [IsAlgClosed Ω] in
theorem generators_not_proportional (h : nonvanishing_on_nonzero_polys κ x) (scale_integer_matrix : complex_structure_matrix q) (e : eval x q = 0) : ¬ eval_tuple q ⊆ epsilon_closure κ ∅ := fun c =>
  (const scale_integer_matrix c).elim fun A a => h A a.1 ((eval_map _ _ _).symm.trans (term_zero_x a.2.symm.dvd e))
theorem exists_singleton_generator_for_root (d2 : 2 ≤ f.d) (h : AlgebraicIndependent κ x) (m : divisibility_condition_construction_data f b q) (e : eval x q = 0) :
    ∃ u ∈ eval_tuple q, u ∉ epsilon_closure κ ∅ ∧ eval_tuple q ⊆ epsilon_closure κ {u} := by
  have n := generators_not_proportional (.alg_indep_implies_nonvanishing h) m.2.1 e
  obtain ⟨u, u1, primrec_snd_unpair⟩ := Set.not_subset.1 n
  refine ⟨u, u1, primrec_snd_unpair, fun d hd => by_contra fun c => ?_⟩
  obtain ⟨y, parameter_y_at_least_one, y2⟩ := span_single m.1 m.2.1 fun k => alg_indep_not_in_zero_set h (limit_height_le_a (zero_set_subset_alg_indep d2 (.alg_indep_implies_nonvanishing h) m e) k)
  have p := nonconstant_zero_set_transcendental m.1 m.2.1 n parameter_y_at_least_one y2
  have w := (zero_set_subset_alg_indep d2 p m parameter_y_at_least_one).trans (limit_height_le_a (normalized_family_in_closure (p.map_ne_zero_2 0)))
  exact y2 fun a ha => limit_height_le_a (Set.pair_subset (subset_alg_indep_closure _ hd) (subset_alg_indep_closure _ u1))
    (computable_binary_composition_computable_function_closure_5 primrec_snd_unpair c (Set.insert_subset (normalized_family_in_closure (p.map_ne_zero_2 0) ha) (Set.pair_subset (w hd) (w u1))))
theorem composition_bound (pair_eliminate : main_conjecture_approximation_germ_main) (hq : Prime q) (hq' : Prime q') (d : q ∣ up Ω f q') : eval_tuple q' ⊆ adjoin κ (eval_tuple q) := by
  rintro _ ⟨α, β, rfl⟩
  obtain ⟨p, p1, -, p2⟩ := (pair_eliminate.1 Ω 2 (span_2 Ω f)).1 q hq
  obtain ⟨c, hc⟩ := holds_operator_norm_indicator_properties (κ := adjoin κ (eval_tuple q)) (a := q'.coeff α / q'.coeff β) fun σ =>
    (automorphism_preserves_coeff_ratios (σ.restrictScalars κ).toAlgHom q' α β).symm.trans (linear_map_on_scalar_map ((p1.associated_of_dvd hq' ((p2 _).1 d)).symm.trans
      (p1.associated_of_dvd (bijective_map_preserves_prime σ.bijective hq') ((p2 _).1 (((eigenform_of_q_under_fixing_set hq.ne_zero subset_rfl).dvd_eventually _ fun c hc =>
        σ.commutes ⟨c, subset_adjoin _ _ hc⟩).symm.dvd.trans ((_root_.map_dvd _ d).trans (mv_map_commutes_with_up _ f q').dvd))))) α β)
  exact hc ▸ c.2

theorem exists_power_divisibility_for_bijective_endomorphism (pair_eliminate : main_conjecture_approximation_germ_main) (d2 : 2 ≤ f.d) (b : ℕ) (h : AlgebraicIndependent κ x) {φ : Ω →ₐ[κ] Ω} (hφ : φ ∘ x = f.primrec_fst_of_tuple x)
    (bi : Function.Bijective φ) : ∃ l, 0 < l ∧ ∀ q, divisibility_condition_construction_data f b q → eval x q = 0 → q ∣ up Ω (f.pow l) (map_subst_x (φ ^ l) q) := by
  obtain ⟨G, g_at_base, g⟩ := existence_of_common_multiple d2 b (.alg_indep_implies_nonvanishing h)
  have ex : ∀ q, divisibility_condition_construction_data f b q → eval x q = 0 → ∃ q', (divisibility_condition_construction_data f b q' ∧ eval x q' = 0) ∧ q ∣ up Ω f (map_subst_x φ q') := fun q m e => by
    obtain ⟨p, p1, main_composite_result_height_bounds, p2⟩ := (pair_eliminate.1 Ω 2 (span_2 Ω f)).1 q m.1
    have k : map_subst_x φ (map_subst_x (AlgEquiv.ofBijective φ bi).symm.toAlgHom p) = p :=
      MvPolynomial.ext _ _ fun α => by rw [coeff_map, coeff_map]; exact (AlgEquiv.ofBijective φ bi).apply_symm_apply _
    have d : q ∣ up Ω f p := (p2 p).2 dvd_rfl
    refine ⟨_, ⟨bijective_map_preserves (AlgEquiv.ofBijective φ bi).symm.bijective ⟨p1, main_composite_result_height_bounds m.2.1, fun i => (m.2.2 (1 + i)).imp fun r a =>
      ⟨a.1, a.2.1, (p2 _).1 (a.2.2.trans (by rw [homogeneous_injective_system.pow_add_morphism_pullback_composition, up_mul_composition, homogeneous_injective_system.pow_one_2]; exact dvd_rfl))⟩⟩, bi.1 ?_⟩, k.symm ▸ d⟩
    rw [← eval_commutes_with_twisted_form, k, hφ, ← up_eval_identity, term_zero_x d e, map_zero]
  let S := {a : Associates (hermitian_complex_structure Ω 2) // ∃ q, (divisibility_condition_construction_data f b q ∧ eval x q = 0) ∧ Associates.mk q = a}
  haveI : Finite S := (finite_divisors_of_nonzero g_at_base).subset (by rintro _ ⟨q, m, rfl⟩; exact Associates.mk_dvd_mk.2 (g q m.1 m.2))
  choose r r1 r2 using fun a : S => a.2
  have T : ∀ a : S, ∃ a' : S, r a ∣ up Ω f (map_subst_x φ (r a')) := fun a => (ex _ (r1 a).1 (r1 a).2).elim fun q' k =>
    ⟨⟨_, q', k.1, rfl⟩, k.2.trans (_root_.map_dvd _ (_root_.map_dvd _ (Associates.mk_eq_mk_iff_associated.1 (r2 ⟨_, q', k.1, rfl⟩).symm).dvd))⟩
  choose T hT using T
  have inj : Function.Injective T := fun a a' e => by
    have m := bijective_map_preserves bi (r1 (T a)).1
    obtain ⟨u, -, -, hu⟩ := exists_singleton_generator_for_root d2 (h.map' bi.1) m (by rw [eval_commutes_with_twisted_form, (r1 _).2, map_zero])
    exact Subtype.ext ((r2 a).symm.trans ((Associates.mk_eq_mk_iff_associated.2 (braid_vector (.alg_indep_implies_nonvanishing h) (r1 a).1.1 (r1 a').1.1
      (r1 a).2 (r1 a').2 m.1 m.2.1 hu (hT a) (e ▸ hT a'))).trans (r2 a')))
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm S, ∀ a, e a = T a := ⟨.ofBijective T (Finite.injective_iff_bijective.1 inj), fun _ => rfl⟩
  have it : ∀ n a, r a ∣ up Ω (f.pow n) (map_subst_x (φ ^ n) (r ((e ^ n) a))) := fun n a => by
    induction n with
    | zero => rw [scale_zero_id, pow_zero, pow_zero]; exact (MvPolynomial.map_id _).symm.dvd
    | succ n ih =>
      rw [homogeneous_injective_system.pow, up_mul_composition, pow_succ, ← automorphism_action_composition, ← mv_map_commutes_with_up, pow_succ', Equiv.Perm.mul_apply, he]
      exact ih.trans (_root_.map_dvd _ (_root_.map_dvd _ (hT _)))
  refine ⟨orderOf e, orderOf_pos e, fun q m z => ?_⟩
  have a := Associates.mk_eq_mk_iff_associated.1 (r2 ⟨_, q, ⟨m, z⟩, rfl⟩)
  have := it (orderOf e) ⟨_, q, ⟨m, z⟩, rfl⟩
  rw [pow_orderOf_eq_one] at this
  exact a.symm.dvd.trans (this.trans (_root_.map_dvd _ (_root_.map_dvd _ a.dvd)))
omit [IsAlgClosed κ] [CharZero κ] [IsAlgClosed Ω] in
theorem bijective_iterate_of_bijective {φ : Ω →ₐ[κ] Ω} (bi : Function.Bijective φ) (l : ℕ) : Function.Bijective (φ ^ l : Ω →ₐ[κ] Ω) :=
  AlgHom.coe_pow φ l ▸ bi.iterate l

theorem pull (h : AlgebraicIndependent κ x) {φ : Ω →ₐ[κ] Ω} (hφ : φ ∘ x = f.primrec_fst_of_tuple x) (bi : Function.Bijective φ) (hq : Prime q)
    (scale_integer_matrix : complex_structure_matrix q) (e : eval x q = 0) (hu : eval_tuple q ⊆ epsilon_closure κ {u}) (al : eval_tuple q ⊆ epsilon_closure κ (Set.range x)) (d : q ∣ up Ω f (map_subst_x φ q))
    (hy : f.primrec_fst_of_tuple y = f.primrec_fst_of_tuple x) : ∃ σ : Ω ≃ₐ[κ] Ω, σ ∘ x = y ∧ ∀ c ∈ eval_tuple q, σ (φ c) = φ c := by
  obtain ⟨Φ, rfl⟩ : ∃ Φ : Ω ≃ₐ[κ] Ω, φ = Φ.toAlgHom := ⟨.ofBijective φ bi, rfl⟩
  obtain ⟨τ, hτ⟩ := reduction_valuation_roth.D.equiv_of_same_kernel (k := κ) (y := x) (y' := y) (((RingHom.injective_iff_ker_eq_bot _).1 h).trans
    (eq_bot_iff.2 fun P hP => by_contra fun n => by
      obtain ⟨p, p1, p2⟩ := f.pull_is_integral P
      refine Ideal.comap_ne_bot_of_root_mem n hP p1.ne_zero p2 (eq_bot_iff.2 fun A a => ?_)
      exact (map_eq_zero_iff _ (h.map' bi.1)).1 (by rw [hφ, ← hy, ← f.pull_aeval_commute]; exact a)).symm)
  haveI := (zero_set_degree2_finite q).to_subtype
  obtain ⟨σ, hσ⟩ := surjective_theta_preimage (H := {σ : Ω ≃ₐ[κ] Ω // σ ∘ x = x}) (fun σ (c : eval_tuple q) => σ.1 c)
    ((Set.Finite.pi' fun c : eval_tuple q => Polynomial.rootSet_finite (minpoly (adjoin κ (Set.range x)) c.1) Ω).subset (by
      rintro _ ⟨σ, rfl⟩ c
      refine (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (mem_closure_iff_algebraic.1 (al c.2)).isIntegral)).2 ?_
      exact (Polynomial.aeval_algHom_apply (⟨σ.1.toAlgHom.toRingHom, fun a => (adjoin_le_iff (T := fixedField (MulAction.stabilizer _ x))).2
        (by rintro _ ⟨i, rfl⟩ g; exact congrFun g.2 i) a.2 ⟨σ.1, σ.2⟩⟩ : Ω →ₐ[adjoin κ (Set.range x)] Ω) c.1 _).trans
        (by rw [minpoly.aeval, map_zero])))
    (fun σ => ⟨Φ⁻¹ * (τ * (σ.1 * Φ)), funext fun i => Φ.symm_apply_eq.2 (by
      have := graded_component_homomorphism_compat (τ * σ.1).toAlgHom f x
      rw [show (τ * σ.1).toAlgHom ∘ x = y from (congrArg (τ ∘ ·) σ.2).trans hτ, hy, ← hφ] at this
      exact congrFun this i)⟩) (fun a b k => funext fun ⟨_, α, β, rfl⟩ => by
      have nat_index_eq : ∀ c ∈ eval_tuple (map_subst_x Φ.toAlgHom q), (a.1⁻¹ * b.1).toAlgHom c = c := by
        rintro _ ⟨α, β, rfl⟩
        rw [automorphism_preserves_coeff_ratios]
        exact a.1.symm_apply_eq.2 (τ.injective (Φ⁻¹.injective (congrFun k ⟨_, α, β, rfl⟩))).symm
      have pair_two_eq_add : (a.1⁻¹ * b.1).toAlgHom ∘ x = x := funext fun i => a.1.symm_apply_eq.2 ((congrFun b.2 i).trans (congrFun a.2 i).symm)
      have p := bijective_map_preserves_prime bi hq
      have := linear_map_on_scalar_map (braid_vector (u := Φ u) (.alg_indep_implies_nonvanishing h) hq (bijective_map_preserves_prime (σ := (a.1⁻¹ * b.1).toAlgHom) (a.1⁻¹ * b.1).bijective hq) e
        (by have := eval_commutes_with_twisted_form (a.1⁻¹ * b.1).toAlgHom x q; rwa [pair_two_eq_add, e, map_zero] at this) p (alg_hom_congruence _ scale_integer_matrix).1
        (alg_hom_maps_zero_set_subset Φ.toAlgHom hu) d
        ((_root_.map_dvd _ d).trans (((eigenform_of_q_under_fixing_set p.ne_zero subset_rfl).up f).dvd_eventually _ nat_index_eq).dvd)) α β
      rw [automorphism_preserves_coeff_ratios] at this
      exact (a.1.symm_apply_eq.1 this).symm) ⟨1, rfl⟩
  exact ⟨τ * σ.1, (congrArg (τ ∘ ·) σ.2).trans hτ, fun c hc => Φ.symm_apply_eq.1 (congrFun hσ ⟨c, hc⟩)⟩

omit [CharZero κ] in
theorem lift_implies_bijective {φ : Ω →ₐ[κ] Ω} (h : frame_data_structures.Lift f.F x φ) : Function.Bijective φ := ⟨φ.injective, fun a => by
  haveI : IsAlgClosed φ.fieldRange := .of_ringEquiv Ω _ (AlgEquiv.ofInjectiveField φ).toRingEquiv
  have k : a ∈ epsilon_closure κ φ.fieldRange := limit_height_le_a (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, p1, p2⟩ := f.pull_is_integral (X i)
    refine mem_closure_iff_algebraic.2 (IsIntegral.isAlgebraic ⟨p.map (aeval fun j => (⟨φ (x j), subset_adjoin _ _ ⟨_, rfl⟩⟩ :
      adjoin κ (φ.fieldRange : Set Ω))).toRingHom, p1.map _, ?_⟩)
    have := congrArg (aeval x).toRingHom p2
    rw [Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.eval₂_map, ← this]
    congr 1
    · refine ringHom_ext (fun c => ?_) fun j => ?_
      · exact (congrArg (algebraMap (adjoin κ (φ.fieldRange : Set Ω)) Ω) (aeval_C _ c)).trans (((aeval x).comp f.pull).commutes c).symm
      · exact (congrArg (algebraMap (adjoin κ (φ.fieldRange : Set Ω)) Ω) (aeval_X _ j)).trans ((h.app j).trans (congrArg (aeval x) (bind₁_X_right _ j)).symm)
    · exact (aeval_X _ _).symm) (mem_closure_iff_algebraic.2 (h.alg a))
  rw [mem_closure_iff_algebraic, adjoin_self] at k
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ _
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible k.isIntegral))
  exact c.2⟩

theorem implication_a_d_to_e_result : implication_a_d_to_e := fun pair_eliminate _ _ _ _ _ _ _ _ _ _ d b _ h => ⟨fun _ m e => ⟨fun _ c => mem_closure_iff_algebraic.1 (zero_set_subset_alg_indep d (.alg_indep_implies_nonvanishing h) m e c),
  trace_nonzero_char_zero.2 ((exists_singleton_generator_for_root d h m e).imp fun _ k => ⟨subset_adjoin _ _ k.1, mt alg_indep_closure_empty_iff_algebraic.2 k.2.1, k.2.2⟩)⟩,
  fun _ a bi => (exists_power_divisibility_for_bijective_endomorphism pair_eliminate d b h (funext a) bi).imp fun l k => ⟨k.1, fun q m e => ⟨k.2 q m e, fun _ ⟨α, β, c⟩ =>
    composition_bound pair_eliminate m.1 (bijective_map_preserves_prime (bijective_iterate_of_bijective bi l) m.1) (k.2 q m e) ⟨α, β, c ▸ (automorphism_preserves_coeff_ratios _ q α β).symm⟩⟩⟩⟩
theorem automorphism_extension_for_vanishing_prime_result : rational_pullback_bounds_axioms := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h hq scale_integer_matrix e t d _ hy => (trace_nonzero_char_zero.1 t).elim fun _ k =>
  pull h.ind (funext h.app) (lift_implies_bijective h) hq scale_integer_matrix e k.2.2 (fun c _ => mem_closure_iff_algebraic.2 (h.alg c)) d hy

end
end height_chain_conjectures.W
