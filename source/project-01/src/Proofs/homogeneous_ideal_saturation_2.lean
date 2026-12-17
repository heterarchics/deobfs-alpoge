import Proofs.effective_nullstellensatz_induction

set_option autoImplicit false
noncomputable section

open MvPolynomial

namespace ideal_saturation_main_theorems.F.ideal_map_homogeneous_saturation
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem map_commutes_homogeneous_component_ideal_map_homogeneous_saturation (φ : A →+* B) (m : ℕ) (f : exponential_map_posdef N A) : map φ (homogeneousComponent m f) = homogeneousComponent m (map φ f) := by
  ext α
  simp [coeff_map, coeff_homogeneousComponent, apply_ite φ]
theorem lift {φ : A →+* B} {m : ℕ} {g : exponential_map_posdef N B} (h : g.IsHomogeneous m) (r : g ∈ Set.range (map φ)) : ∃ f : exponential_map_posdef N A, f.IsHomogeneous m ∧ map φ f = g :=
  let ⟨f, e⟩ := r
  ⟨_, homogeneousComponent_isHomogeneous m f, by rw [map_commutes_homogeneous_component_ideal_map_homogeneous_saturation, e, homogeneousComponent_of_mem h, ite_eq_left rfl]⟩
theorem ideal_contains_poly_if_all_homogeneous_components_in {I : Ideal (exponential_map_posdef N A)} {f : exponential_map_posdef N A} (h : ∀ m, homogeneousComponent m f ∈ I) : f ∈ I := f.sum_homogeneousComponent ▸ sum_mem fun m _ => h m
theorem ideal_map_preserves_homogeneous_component_membership (φ : A →+* B) {I : Ideal (exponential_map_posdef N A)} (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) : ∀ f ∈ I.map (map φ), ∀ m, homogeneousComponent m f ∈ I.map (map φ) := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin N) (R := B)
  have e : I.map (map φ) = Ideal.span {g | ∃ f ∈ I, ∃ m, map φ (homogeneousComponent m f) = g} := le_antisymm
    (Ideal.map_le_iff_le_comap.2 fun f p => ideal_contains_poly_if_all_homogeneous_components_in fun m => Ideal.subset_span ⟨f, p, m, rfl⟩) (Ideal.span_le.2 (by
      rintro _ ⟨f, p, m, rfl⟩
      exact Ideal.mem_map_of_mem _ (h f p m)))
  rw [e]
  refine fun f p m => (decomposition.decompose'_apply f m) ▸ Ideal.homogeneous_span (homogeneousSubmodule (Fin N) B) _ ?_ m p
  rintro _ ⟨f, -, m, rfl⟩
  exact ⟨m, (homogeneousComponent_isHomogeneous m f).map φ⟩
theorem lift_mv_poly {φ : A →+* B} (s : Function.Surjective φ) {π : A} (k : RingHom.ker φ = Ideal.span {π}) (I : Ideal (exponential_map_posdef N A)) :
    (I.map (map φ)).comap (map φ) = I ⊔ Ideal.span {C π} := by
  rw [Ideal.comap_map_of_surjective _ (map_surjective φ s), ← RingHom.ker_eq_comap_bot, ker_map, k, Ideal.map_span, Set.image_singleton]
theorem mul_mem_pow_subgroup {D : Type} [CommRing D] (φ : A →+* B) (ψ : B →+* D) (I : Ideal (exponential_map_posdef N A)) : (I.map (map φ)).map (map ψ) = I.map (map (ψ.comp φ)) :=
  (I.map_map _ _).trans (congrArg I.map (RingHom.ext (map_map φ ψ)))
theorem projection_le_any {I P : Ideal (exponential_map_posdef N A)} (p : P.IsPrime) (h : I ≤ P) {l : Fin N} (n : X l ∉ P) : saturation_2 I ≤ P := fun _ m =>
  let ⟨e, q⟩ := m l
  (p.mem_or_mem (h q)).resolve_left fun r => n (p.mem_of_pow_mem e r)
theorem mem_2 {R : Type} [CommRing R] {J : Ideal R} {t f : R} : f ∈ J ⊔ Ideal.span {t} ↔ ∃ g, f - t * g ∈ J := by
  rw [sup_comm, Ideal.mem_span_singleton_sup]
  exact exists_congr fun g => ⟨fun ⟨u, m, e⟩ => by rwa [← e, mul_comm, add_sub_cancel_left], fun m => ⟨_, m, by ring⟩⟩
theorem to_fin_conversion {R : Type} [CommRing R] {J P : Ideal R} {t x a h : R} (p : P.IsPrime) (le : J ⊔ Ideal.span {t} ≤ P) (c : ∀ f, t * f ∈ J → f ∈ J)
    (s : ∀ f ∈ P, ∃ E : ℕ, x ^ E * (a * f) ∈ J ⊔ Ideal.span {t}) (n : h ∉ P) (j : ℕ) (f w : R) (m : h * f - t ^ j * w ∈ J) : ∃ (E : ℕ) (g : R), x ^ E * a ^ j * f - t ^ j * g ∈ J := by
  induction j generalizing f w with
  | zero => exact ⟨0, f, by simp⟩
  | succ j ih =>
    obtain ⟨E, q⟩ := s f ((p.mem_or_mem (le (mem_2.2 ⟨t ^ j * w, by rwa [← mul_assoc, ← pow_succ']⟩))).resolve_left n)
    obtain ⟨f', q⟩ := mem_2.1 q
    obtain ⟨E', g, r⟩ := ih f' (x ^ E * a * w) (c _ (by convert sub_mem (J.mul_mem_left (x ^ E * a) m) (J.mul_mem_left h q) using 1; ring))
    exact ⟨E + E', g, by convert add_mem (J.mul_mem_left (x ^ E' * a ^ j) q) (J.mul_mem_left t r) using 1; ring⟩
theorem iterate_lift_bounded {k : Type} [Field k] {φ : A →+* k} (coeff_map_sum : Function.Surjective φ) {π : A} (ke : RingHom.ker φ = Ideal.span {π}) {J P : Ideal (exponential_map_posdef N A)}
    (left_kernel_of_one_minus_eps : ∀ f ∈ J, ∀ m, homogeneousComponent m f ∈ J) (c : ∀ f, C π * f ∈ J → f ∈ J) (p : P.IsPrime) (hP : ∀ f ∈ P, ∀ m, homogeneousComponent m f ∈ P)
    (le : J ⊔ Ideal.span {C π} ≤ P) {l : Fin N} (n : X l ∉ P) {e e₀ : ℕ} {a : Fin N → exponential_map_posdef N A}
    (ha : ∀ l, (a l).IsHomogeneous e ∧ X l ^ e - a l ∈ P ∧ ∀ f ∈ P, truncation_cone_approximation (J ⊔ Ideal.span {C π}) (a l * f)) (reg : uniform_degree_saturation e₀ (P.map (map φ)))
    (pair_to_vector_embedding : ∀ m, ∃ j₀, ∀ (f h : exponential_map_posdef N A) (j : ℕ), f.IsHomogeneous m → f ∉ J ⊔ Ideal.span {C π} → h ∉ P → h * f ∈ J ⊔ Ideal.span {C π ^ j} → j ≤ j₀) :
    P = saturation_2 (J ⊔ Ideal.span {C π}) := by
  refine le_antisymm (fun f₀ m => ideal_contains_poly_if_all_homogeneous_components_in (I := saturation_2 _) fun m₀ l₀ => ⟨e₀, by_contra fun ho => ?_⟩) (projection_le_any p le n)
  have mv_polynomial_C_valid : ∀ f, map φ f ∈ P.map (map φ) → f ∈ P := fun f q => ((lift_mv_poly coeff_map_sum ke P).trans (sup_eq_left.2 (le_sup_right.trans le))).le q
  have and_of_pred : ∀ E j : ℕ, X l ^ E * a l ^ j ∉ P := fun E j q => n ((p.mem_or_mem q).elim (p.mem_of_pow_mem E) fun r =>
    p.mem_of_pow_mem e (by simpa using add_mem (ha l).2.1 (p.mem_of_pow_mem j r)))
  have conjugate_clm : ∀ (j : ℕ) f, C π ^ j * f ∈ J → f ∈ J := fun j => by
    induction j with
    | zero => simp
    | succ j ih => exact fun f q => c f (ih _ (by rwa [← mul_assoc, ← pow_succ]))
  obtain ⟨j₀, hj⟩ := pair_to_vector_embedding (e₀ + m₀)
  suffices k : ∀ j : ℕ, ∃ f h w : exponential_map_posdef N A, f.IsHomogeneous (e₀ + m₀) ∧ f ∉ J ⊔ Ideal.span {C π} ∧ h ∉ P ∧ h * f - C π ^ (j + 1) * w ∈ J by
    obtain ⟨f, h, w, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := k j₀
    exact (hj f h _ a1 a2 a3 (mem_2.2 ⟨w, a_le_t_minus_invR_times_J_with_Q⟩)).not_gt j₀.lt_succ_self
  intro j
  induction j with
  | zero =>
    obtain ⟨E, q⟩ := (ha l).2.2 _ (P.mul_mem_left (X l₀ ^ e₀) (hP f₀ m m₀)) l
    obtain ⟨w, q⟩ := mem_2.1 q
    exact ⟨_, _, w, (isHomogeneous_X_pow l₀ e₀).mul (homogeneousComponent_isHomogeneous m₀ f₀), ho, and_of_pred E 1, by rwa [zero_add, pow_one, pow_one, mul_assoc]⟩
  | succ j ih =>
    obtain ⟨f, h, w, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := ih
    choose E' g' hg using fun i => to_fin_conversion p le c (fun f q => (ha i).2.2 f q i) a3 _ f w a_le_t_minus_invR_times_J_with_Q
    obtain ⟨E, hE⟩ := Finite.exists_le E'
    obtain ⟨b, hb⟩ : ∃ b : Fin N → exponential_map_posdef N A, ∀ i, b i = X i ^ E * a i ^ (j + 1) := ⟨_, fun _ => rfl⟩
    have box_power : ∀ i, X i ^ (E + e * (j + 1)) - b i ∈ P := fun i => by
      rw [hb, pow_add, ← mul_sub, pow_mul]
      exact P.mul_mem_left _ (P.mem_of_dvd (sub_dvd_pow_sub_pow _ _ _) (ha i).2.1)
    choose g g1 g2 using fun i => show ∃ g : exponential_map_posdef N A, g.IsHomogeneous (E + e * (j + 1) + (e₀ + m₀)) ∧ b i * f - C π ^ (j + 1) * g ∈ J from by
      have := left_kernel_of_one_minus_eps _ (J.mul_mem_left (X i ^ (E - E' i)) (hg i)) (E + e * (j + 1) + (e₀ + m₀))
      rw [mul_sub, ← mul_assoc, ← mul_assoc, pow_sub_mul_pow _ (hE i), mul_left_comm, map_sub, ← map_pow, homogeneousComponent_C_mul, map_pow,
        homogeneousComponent_of_mem (((isHomogeneous_X_pow i E).mul ((ha i).1.pow _)).mul a1), ite_eq_left rfl, ← hb] at this
      exact ⟨_, homogeneousComponent_isHomogeneous _ _, this⟩
    obtain ⟨G, ideal_dimension_formula, G2⟩ := (reg _ le_self_add).2 _ (fun i => map φ (g i)) (fun i => (g1 i).map φ) fun i i' _ => ⟨0, by
      have q : b i' * g i - b i * g i' ∈ P := le (Ideal.mem_sup_left (conjugate_clm (j + 1) _ (by
        convert sub_mem (J.mul_mem_left (b i) (g2 i')) (J.mul_mem_left (b i') (g2 i)) using 1; ring)))
      have : X i' ^ (E + e * (j + 1)) * g i - X i ^ (E + e * (j + 1)) * g i' ∈ P := by
        convert add_mem q (sub_mem (P.mul_mem_right (g i) (box_power i')) (P.mul_mem_right (g i') (box_power i))) using 1; ring
      simpa using Ideal.mem_map_of_mem (map φ) this⟩
    obtain ⟨G, field_torsion_bound, rfl⟩ := lift ideal_dimension_formula (map_surjective φ coeff_map_sum G)
    have q : g l - X l ^ (E + e * (j + 1)) * G ∈ P := projection_le_any p le_rfl n fun i => (G2 l i).imp fun r q => mv_polynomial_C_valid _ (by simpa using q)
    obtain ⟨E₁, q⟩ := (ha l).2.2 (g l - b l * G) (by convert add_mem q (P.mul_mem_right G (box_power l)) using 1; ring) l
    obtain ⟨w', q⟩ := mem_2.1 q
    have hh := IsHomogeneous.sub a1 (field_torsion_bound.C_mul (π ^ (j + 1)))
    rw [C_pow] at hh
    refine ⟨f - C π ^ (j + 1) * G, X l ^ (E₁ + E) * a l ^ (j + 2), w', hh, fun r => a2 ?_, and_of_pred (E₁ + E) (j + 2), ?_⟩
    · obtain ⟨u, r⟩ := mem_2.1 r
      exact mem_2.2 ⟨u + C π ^ j * G, by convert r using 1; ring⟩
    · convert add_mem (J.mul_mem_left (X l ^ E₁ * a l) (g2 l)) (J.mul_mem_left (C π ^ (j + 1)) q) using 1
      rw [hb]
      ring

variable {k : Type} [Field k] {J : Type}
theorem gen_commutes_with_ring_hom (φ : A →+* B) (G : J → exponential_map_posdef N A) : gen (span_2 φ G) = (gen G).map (map φ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl
theorem preserves_finiteness_condition_under_map (φ : A →+* B) {c : ℕ} {G : J → exponential_map_posdef N A} (h : strong_effective_nullstellensatz_c c G) : strong_effective_nullstellensatz_c c (span_2 φ G) := fun k _ ψ x o => by
  obtain ⟨ι, κ, u, a, b⟩ := h k (ψ.comp φ) x ⟨o.1, fun f m => (eval₂_map φ x ψ f).symm.trans (o.2 _ ((gen_commutes_with_ring_hom φ G).ge (Ideal.mem_map_of_mem _ m)))⟩
  refine ⟨ι, κ, map φ u, fun j => (gen_commutes_with_ring_hom φ (G ∘ ι)).ge ((map_mul (map φ) u (G j)) ▸ Ideal.mem_map_of_mem _ (a j)), ?_⟩
  rwa [show det_update_col_def (span_2 φ G) ι κ = map φ (det_update_col_def G ι κ) from ((RingHom.map_det _ _).trans (congrArg Matrix.det (Matrix.ext fun i j => pderiv_map.symm))).symm,
    ← map_mul, eval₂_map]
theorem eval_map_ideal_equivalence (φ : A →+* B) (ψ : B →+* k) (I : Ideal (exponential_map_posdef N A)) {x : Fin N → k} (h : ∀ f ∈ I.map (map φ), eval₂ ψ x f = 0) :
    (∀ f ∈ I, eval₂ (ψ.comp φ) x f = 0) ∧ base_to_add_hom I (ψ.comp φ) x = base_to_add_hom (I.map (map φ)) ψ x := by
  refine ⟨fun f m => (eval₂_map φ x ψ f).symm.trans (h _ (Ideal.mem_map_of_mem _ m)), Set.ext fun w => ⟨fun t f m => ?_, fun t f m => ?_⟩⟩
  · induction m using Submodule.span_induction with
    | mem g q =>
      obtain ⟨g, q, rfl⟩ := q
      simpa only [pderiv_map, eval₂_map] using t g q
    | zero => simp
    | add a b _ _ p q => simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, p, q, add_zero]
    | smul a b m q =>
      simp only [smul_eq_mul, Derivation.leibniz, eval₂_add, eval₂_mul, h b m, zero_mul, add_zero, mul_assoc, ← Finset.mul_sum, q, mul_zero]
  · simpa only [pderiv_map, eval₂_map] using t _ (Ideal.mem_map_of_mem _ m)
theorem orbit_set_is_closed [IsAlgClosed k] (O : ValuationSubring k) : IsAlgClosed (IsLocalRing.ResidueField O) := IsAlgClosed.of_exists_root _ fun p equiv_fin_to_finsupp ir => by
  obtain ⟨q, rfl, d, m⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.map_surjective _ IsLocalRing.residue_surjective p) equiv_fin_to_finsupp
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero k q (d.trans_ne (Polynomial.degree_pos_of_irreducible ir).ne')
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O x from ⟨q, m, hx⟩)
  refine ⟨IsLocalRing.residue O y, ?_⟩
  rw [Polynomial.aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective O k), Polynomial.coe_aeval_eq_eval] at hx
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hx, map_zero]
theorem scaled_y0 [IsAlgClosed k] {I : Ideal (exponential_map_posdef N k)} {k' : Type} [Field k'] {φ : k →+* k'} {x : Fin N → k'} (h : is_pull_family I φ x) : ∃ y, is_pull_family I (RingHom.id k) y := by
  by_contra n
  refine h.1 (funext fun l => ?_)
  have : X l ∈ I.radical := (vanishingIdeal_zeroLocus_eq_radical (K := k) I).le (mem_vanishingIdeal_iff.2 fun y m => by_contra fun q =>
    n ⟨y, fun z => q (by simp [z]), m⟩)
  obtain ⟨r, m⟩ := this
  exact eq_zero_of_pow_eq_zero (n := r) (by simpa using h.2 _ m)
theorem aux_mvpoly_construction {P : Ideal (exponential_map_posdef N k)} (p : P.IsPrime) {l : Fin N} (n : X l ∉ P) : ∃ (L : Type) (_ : Field L) (φ : k →+* L) (x : Fin N → L), is_pull_family P φ x := by
  let ψ := (algebraMap _ (FractionRing (exponential_map_posdef N k ⧸ P))).comp (Ideal.Quotient.mk P)
  have z : ∀ f, ψ f = 0 ↔ f ∈ P := fun f => (map_eq_zero_iff _ (IsFractionRing.injective (exponential_map_posdef N k ⧸ P) _)).trans Ideal.Quotient.eq_zero_iff_mem
  exact ⟨_, inferInstance, ψ.comp C, fun i => ψ (X i), fun e => n ((z _).1 (congrFun e l)), fun f m => (map_mvPolynomial_eq_eval₂ ψ f).symm.trans ((z f).2 m)⟩

theorem primary_implication_chain_for_ideal_bounds : base_hypotheses_structure → homogeneous_ideal_has_degree_bound → bounded_degree_factorization_effective_nullstellensatz_implication_chain → witt_vector_valuation_filtration := by
  intro _ zeta_norm_bounds pair_to_vector_embedding N n K _ _ O π I adjugate_times_eval ir sum_is_type_fn multi_index_sub_add_single ho sj P pt
  have k := pair_to_vector_embedding N n K O π I adjugate_times_eval ir sum_is_type_fn multi_index_sub_add_single ho sj P pt
  obtain ⟨p, hP, le, ⟨l, hl⟩, e, a, ha⟩ := pt
  obtain ⟨e₀, reg⟩ := zeta_norm_bounds N _ _ (ideal_map_homogeneous_saturation.ideal_map_preserves_homogeneous_component_membership (IsLocalRing.residue O) hP)
  refine ideal_map_homogeneous_saturation.iterate_lift_bounded (J := I.comap (map O.subtype)) IsLocalRing.residue_surjective (IsLocalRing.ker_residue.trans ir.maximalIdeal_eq)
    (fun f m j => Ideal.mem_comap.2 ((ideal_map_homogeneous_saturation.map_commutes_homogeneous_component_ideal_map_homogeneous_saturation O.subtype j f).symm ▸ ho _ m j)) (fun f m => ?_) p hP le hl ha reg k
  rw [Ideal.mem_comap, map_mul, map_C] at m
  exact (I.unit_mul_mem_iff_mem ((IsUnit.mk0 _ fun z => ir.ne_zero (Subtype.ext z)).map C)).1 m

open IsLocalRing in
theorem secondary_implication_chain_for_nullstellensatz : base_hypotheses_structure → strong_effective_nullstellensatz_inductive_step → matrix_split_data → witt_vector_valuation_filtration → primality_preserved_under_field_maps → preconnected_nonvanishing_set := by
  intro o r_log_bound sp cl pu N n K _ _ O π I adjugate_times_eval ir sum_is_type_fn multi_index_sub_add_single ho sj _ k _ φ
  have fb : ∀ {k₁ k₂ : Type} [Field k₁] [Field k₂] (ψ : k₁ →+* k₂) (T : Ideal (exponential_map_posdef N k₁)), (T.map (map ψ)).comap (map ψ) = T ∧ saturation_2 (T.map (map ψ)) = (saturation_2 T).map (map ψ) :=
    fun {k₁ k₂} _ _ ψ T => by
      let _ := ψ.toAlgebra
      exact (o.field N k₁ k₂ T).imp_right And.left
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J, J = I.comap (map O.subtype) := ⟨_, rfl⟩
  have h_kernel_eq : J.map (map O.subtype) = I := left_kernel_of_one_minus_eps ▸ (o.closure N K K O O (RingHom.id O) I fun _ => rfl).1
  have hj : Hom J := left_kernel_of_one_minus_eps ▸ fun f m j => Ideal.mem_comap.2 ((map_commutes_homogeneous_component_ideal_map_homogeneous_saturation O.subtype j f).symm ▸ ho _ m j)
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian J)
  have sc := r_log_bound N n K O π I adjugate_times_eval ir sum_is_type_fn multi_index_sub_add_single ho sj q G (hG.trans left_kernel_of_one_minus_eps)
  rw [← left_kernel_of_one_minus_eps] at sj ⊢
  by_cases i : RingHom.ker φ = ⊥
  · obtain ⟨ψ, rfl⟩ : ∃ ψ : K →+* k, ψ.comp O.subtype = φ :=
      ⟨IsFractionRing.lift ((RingHom.injective_iff_ker_eq_bot φ).2 i), RingHom.ext (IsFractionRing.lift_algebraMap ((RingHom.injective_iff_ker_eq_bot φ).2 i))⟩
    obtain ⟨P, p, h, -⟩ := sum_is_type_fn.integral k ψ
    rw [← mul_mem_pow_subgroup, h_kernel_eq]
    exact (Ideal.ext h : P = saturation_2 _) ▸ p
  have : IsLocalHom φ := ⟨fun a u => by_contra fun z => u.ne_zero ((eq_maximalIdeal ((RingHom.ker_isPrime φ).isMaximal i)).ge z)⟩
  obtain ⟨O', h', lo⟩ := exists_factor_valuationRing ((algebraMap K (AlgebraicClosure K)).comp O.subtype)
  obtain ⟨f, lo, hf⟩ : ∃ f : O →+* O', IsLocalHom f ∧ ∀ x, (f x : AlgebraicClosure K) = algebraMap K _ x := ⟨_, lo, fun _ => rfl⟩
  have := orbit_set_is_closed O'
  rw [← ResidueField.lift_comp_residue φ, ← mul_mem_pow_subgroup, (fb _ _).2]
  refine pu N _ _ k (ResidueField.map f) _ _ ?_
  rw [← (fb _ _).2, mul_mem_pow_subgroup, ResidueField.map_comp_residue]
  obtain ⟨y, hy⟩ : ∃ y, is_pull_family (J.map (map ((residue O').comp f))) (RingHom.id _) y := by
    obtain ⟨P, p, h, h1⟩ := sum_is_type_fn.integral _ (algebraMap K (AlgebraicClosure K))
    obtain ⟨l, hl⟩ : ∃ l, X l ∉ P := by_contra fun z => p.ne_top ((Ideal.eq_top_iff_one P).2 ((h 1).2 fun l =>
      (z ⟨l, fun m => X_ne_zero l (h1 _ m (isHomogeneous_X _ l))⟩).elim))
    obtain ⟨L, _, ψ, x, x0, hx⟩ := aux_mvpoly_construction p hl
    obtain ⟨k', _, φ', x', z, hz⟩ := o.proper N O' L (ψ.comp O'.subtype) x x0
    refine scaled_y0 (φ := φ') ⟨z, fun g m => (Ideal.map_le_iff_le_comap (K := RingHom.ker (eval₂Hom φ' x'))).2 (fun g m => ideal_contains_poly_if_all_homogeneous_components_in fun j => ?_) m⟩
    have := hz _ j ((homogeneousComponent_isHomogeneous j g).map f) (by
      have := hx (map _ (map O.subtype (homogeneousComponent j g))) ((h _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h_kernel_eq.le (Ideal.mem_map_of_mem _ (hj g m j))))⟩)
      rw [eval₂_map, eval₂_map] at this
      rw [eval₂_map]
      rwa [show (ψ.comp O'.subtype).comp f = (ψ.comp (algebraMap K _)).comp O.subtype from RingHom.ext fun a => congrArg ψ (hf a)])
    rw [eval₂_map] at this
    exact (eval₂_map _ _ _ _).trans this
  have gb_result := (gen_commutes_with_ring_hom ((residue O').comp f) G).trans (congrArg _ hG)
  obtain ⟨P, pt⟩ := sp N _ _ _ _ y (gb_result.symm ▸ ideal_map_preserves_homogeneous_component_membership _ hj) (preserves_finiteness_condition_under_map _ sc) (gb_result.symm ▸ hy)
  rw [gb_result] at pt
  obtain ⟨p, hP, le, ⟨l, hl⟩, e, a, ha⟩ := pt
  suffices hle : P ≤ saturation_2 (J.map (map ((residue O').comp f))) from (congrArg Ideal.IsPrime (le_antisymm hle (projection_le_any p le hl))).mp p
  intro F m
  classical
  choose s hs using residue_surjective (R := O')
  let K' := IntermediateField.adjoin K ((fun c => (s c : AlgebraicClosure K)) '' ↑(F.coeffs ∪ Finset.univ.biUnion fun l => (a l).coeffs))
  have : FiniteDimensional K K' := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField K' := NumberField.of_module_finite K K'
  obtain ⟨V, hV⟩ : ∃ V : ValuationSubring K', ∀ x, x ∈ V ↔ x.1 ∈ O' := ⟨O'.comap K'.val.toRingHom, fun _ => Iff.rfl⟩
  let ι : V →+* O' := (K'.val.toRingHom.comp V.subtype).codRestrict O' fun x => (hV _).1 x.2
  let g : O →+* V := ((algebraMap K K').comp O.subtype).codRestrict V fun x => (hV _).2 ((congrArg (· ∈ O') (hf x)).mp (f x).2)
  have image_preserves_family : ((residue O').comp ι).comp g = (residue O').comp f := congrArg (residue O').comp (RingHom.ext fun x => Subtype.ext (hf x).symm : ι.comp g = f)
  have un : ∀ {L : Type} [Field L] (W : ValuationSubring L) (x : W), IsUnit x ↔ x.1 ≠ 0 ∧ x.1⁻¹ ∈ W := fun W x =>
    ⟨fun u => let ⟨y, e⟩ := u.exists_right_inv; have e' : x.1 * y.1 = 1 := congrArg Subtype.val e
      ⟨left_ne_zero_of_mul_eq_one e', eq_inv_of_mul_eq_one_right e' ▸ y.2⟩, fun ⟨z, m⟩ => .of_mul_eq_one ⟨_, m⟩ (Subtype.ext (mul_inv_cancel₀ z))⟩
  have : IsLocalHom ι := ⟨fun x u => (un V x).2 ⟨fun z => ((un O' _).1 u).1 (congrArg Subtype.val z), (hV _).2 ((un O' _).1 u).2⟩⟩
  have formal_derivative_lift : IsDiscreteValuationRing V := by
    rcases (o.valuation_facts.2 K').1 V with t | ⟨v, t⟩
    · refine (ir.not_isUnit (lo.1 π ((un O' _).2 ?_))).elim
      rw [hf]
      exact ⟨(map_ne_zero _).2 fun z => ir.ne_zero (Subtype.ext z), (hV (algebraMap K K' π)⁻¹).1 (t.ge trivial)⟩
    · rw [t]
      infer_instance
  obtain ⟨ϖ, h_irreducible_11⟩ := IsDiscreteValuationRing.exists_irreducible V
  have h_wronskian_commute : (I.map (map (algebraMap K K'))).comap (map V.subtype) = J.map (map g) := left_kernel_of_one_minus_eps ▸ (o.closure N K K' O V g I fun _ => rfl).2
  have ce : ∀ u, map ((residue O').comp ι) u ∈ J.map (map ((residue O').comp f)) ↔ u ∈ J.map (map g) ⊔ Ideal.span {C ϖ} := fun u => by
    rw [← lift_mv_poly residue_surjective (ker_residue.trans h_irreducible_11.maximalIdeal_eq), ← image_preserves_family, ← mul_mem_pow_subgroup, ← ResidueField.map_comp_residue, ← mul_mem_pow_subgroup, ← map_map, ← Ideal.mem_comap, (fb _ _).1]
    rfl
  have m_theorem : ∀ u : exponential_map_posdef N _, u.coeffs ⊆ (F.coeffs ∪ Finset.univ.biUnion fun l => (a l).coeffs) → u ∈ Set.range (map ((residue O').comp ι)) := fun u h =>
    mem_range_map_iff_coeffs_subset.2 fun c m => ⟨⟨⟨s c, IntermediateField.subset_adjoin _ _ ⟨c, h m, rfl⟩⟩, (hV _).2 (s c).2⟩, hs c⟩
  obtain ⟨F', hF⟩ := m_theorem F Finset.subset_union_left
  choose a' a1 a2 using fun l => lift (ha l).1 (m_theorem _ ((Finset.subset_biUnion_of_mem (fun l => (a l).coeffs) (Finset.mem_univ l)).trans Finset.subset_union_right))
  have c := cl N n K' V ϖ (I.map (map (algebraMap K K'))) formal_derivative_lift h_irreducible_11 ⟨fun k _ ψ => (mul_mem_pow_subgroup _ ψ I).symm ▸ sum_is_type_fn.integral k _, fun k _ ψ x z h =>
      (eval_map_ideal_equivalence _ ψ I h).2 ▸ sum_is_type_fn.smooth k _ x z (eval_map_ideal_equivalence _ ψ I h).1⟩ (by rw [(fb _ _).2, multi_index_sub_add_single]) (ideal_map_preserves_homogeneous_component_membership _ ho)
    (h_wronskian_commute.symm ▸ fun k _ ψ x z h => (eval_map_ideal_equivalence g ψ J h).2 ▸ sj k _ x z (eval_map_ideal_equivalence g ψ J h).1) (P.comap (map ((residue O').comp ι)))
  rw [h_wronskian_commute] at c
  replace c := (c ⟨p.comap _, fun u m j => Ideal.mem_comap.2 ((map_commutes_homogeneous_component_ideal_map_homogeneous_saturation ((residue O').comp ι) j u).symm ▸ hP _ m j), fun u m => le ((ce u).2 m), ⟨l, fun m => hl (by simpa using m)⟩, e, a',
    fun l => ⟨a1 l, Ideal.mem_comap.2 (by rw [map_sub, map_pow, map_X, a2]; exact (ha l).2.1), fun u m i => ((ha l).2.2 _ m i).imp fun r t => (ce _).1 (by
      rwa [map_mul, map_mul, map_pow, map_X, a2])⟩⟩).le (show F' ∈ _ from Ideal.mem_comap.2 (hF.symm ▸ m))
  exact fun i => (c i).imp fun r t => by simpa only [map_mul, map_pow, map_X, hF] using (ce _).2 t

end ideal_saturation_main_theorems.F.ideal_map_homogeneous_saturation
