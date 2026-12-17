module
public import Proofs.fast_growing_dependence_bounds
public import Proofs.log_house_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.bounded_integral_presentation
namespace monic_factorization_degree_bounds

open bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.nonarchimedean_valuation_structures
open scoped Nat

section Weighted
variable {σ k : Type*} [Field k]

def polynomial_substitution_hom (w : ℕ) : Polynomial (MvPolynomial σ k) →+* MvPolynomial (Option σ) k :=
  Polynomial.eval₂RingHom (MvPolynomial.rename some).toRingHom (MvPolynomial.X none ^ w)

theorem polynomial_substitution_expansion (w : ℕ) (P : Polynomial (MvPolynomial σ k)) :
    polynomial_substitution_hom w P = ∑ i ∈ P.support,
        MvPolynomial.rename some (P.coeff i) * MvPolynomial.X none ^ (w * i) := by
  simp [polynomial_substitution_hom, Polynomial.eval₂_eq_sum, Polynomial.sum_def, pow_mul]

theorem substitution_coefficient_extraction {w : ℕ} (hw : 0 < w) (P : Polynomial (MvPolynomial σ k)) (j : ℕ) (m : σ →₀
    ℕ) :
    (polynomial_substitution_hom w P).coeff (m.mapDomain some + Finsupp.single none (w * j)) = (P.coeff j).coeff m :=
        by
  classical
  have hnone : ∀ u : σ →₀ ℕ, u.mapDomain some none = 0 := fun u =>
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  rw [polynomial_substitution_expansion, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial', mul_one]
  rw [Finset.sum_eq_single j]
  · simp only [le_add_self, ↓reduceIte]
    rw [add_tsub_cancel_right,
      MvPolynomial.coeff_rename_mapDomain _ (Option.some_injective _)]
  · intro i _ hij
    split_ifs with hle
    · apply MvPolynomial.coeff_rename_eq_zero
      intro u hu
      have h1 := congrArg (fun d : Option σ →₀ ℕ => d none) hu
      have h2 := hle none
      simp [hnone] at h1 h2
      exact absurd (Nat.eq_of_mul_eq_mul_left hw (by omega)) hij
    · rfl
  · intro hj
    rw [Polynomial.notMem_support_iff.1 hj]
    simp

theorem substitution_degree_bound_monic_factorization_degree_bounds {w : ℕ} (hw : 0 < w) (P : Polynomial (MvPolynomial σ k)) (j : ℕ)
    (hj : P.coeff j ≠ 0) : (P.coeff j).totalDegree + w * j ≤ (polynomial_substitution_hom w P).totalDegree := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (P.coeff j).support
    (MvPolynomial.support_nonempty.2 hj) (fun s => s.sum fun _ e => e)
  have hmem : m.mapDomain some + Finsupp.single none (w * j) ∈ (polynomial_substitution_hom w P).support := by
    rw [MvPolynomial.mem_support_iff, substitution_coefficient_extraction hw]
    exact MvPolynomial.mem_support_iff.1 hm
  have := MvPolynomial.le_totalDegree hmem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at this
  rw [MvPolynomial.totalDegree, hmax]
  exact this

theorem substitution_nonzero_monic_factorization_degree_bounds {w : ℕ} (hw : 0 < w) {P : Polynomial (MvPolynomial σ k)} {j : ℕ} (hj :
    P.coeff j = 1) :
    polynomial_substitution_hom w P ≠ 0 := by
  intro h
  have := substitution_coefficient_extraction hw P j 0
  rw [h, hj] at this
  simp at this

theorem substitution_total_degree_bound {w c : ℕ} (P : Polynomial (MvPolynomial σ k))
    (h : ∀ i ≤ P.natDegree,
        (P.coeff i).totalDegree + w * i ≤ c) : (polynomial_substitution_hom w P).totalDegree ≤ c := by
  rw [polynomial_substitution_expansion]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add
      (MvPolynomial.totalDegree_rename_le _ _)
    ?_).trans (h i (Polynomial.le_natDegree_of_mem_supp i hi)))
  rw [MvPolynomial.totalDegree_X_pow]

theorem total_degree_bound_factor {w : ℕ} (hw : 0 < w) {A B P : Polynomial (MvPolynomial σ k)} (hA :
    A.Monic)
    (hB : B.Monic) (hAB : A * B = P)
    (hP : ∀ i ≤ P.natDegree, (P.coeff i).totalDegree + w * i ≤ w * P.natDegree) (j : ℕ) :
    (A.coeff j).totalDegree ≤ w * A.natDegree := by
  have h_poly_coeff_nonneg := substitution_nonzero_monic_factorization_degree_bounds (w := w) hw hA.coeff_natDegree
  have hB0 := substitution_nonzero_monic_factorization_degree_bounds (w := w) hw hB.coeff_natDegree
  have last_witness := substitution_degree_bound_monic_factorization_degree_bounds hw A _ (by rw [hA.coeff_natDegree]; exact one_ne_zero)
  have h_degree_bound_16 := substitution_degree_bound_monic_factorization_degree_bounds hw B _ (by rw [hB.coeff_natDegree]; exact one_ne_zero)
  rw [hA.coeff_natDegree, MvPolynomial.totalDegree_one] at last_witness
  rw [hB.coeff_natDegree, MvPolynomial.totalDegree_one] at h_degree_bound_16
  have surj_witness := substitution_total_degree_bound (w := w) P hP
  rw [← hAB, map_mul, MvPolynomial.totalDegree_mul_of_isDomain h_poly_coeff_nonneg hB0, hA.natDegree_mul hB] at surj_witness
  have lex_value_group : (polynomial_substitution_hom w A).totalDegree ≤ w * A.natDegree := by nlinarith
  by_cases hj : A.coeff j = 0
  · rw [hj, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  · exact le_trans (Nat.le_add_right _ _) ((substitution_degree_bound_monic_factorization_degree_bounds hw A j hj).trans lex_value_group)

end Weighted

section epi_spec_lifting_property
variable {R : Type*} [CommRing R] [IsDomain R]

theorem monic_not_irreducible_factorization {P : Polynomial R} (hP : P.Monic) (h : ¬Irreducible P) :
    ∃ A B : Polynomial R, A.Monic ∧ B.Monic ∧ A * B = P ∧
      ((0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0) := by
  rw [hP.irreducible_iff_natDegree] at h
  push Not at h
  by_cases h1 : P = 1
  · exact ⟨1, 1, Polynomial.monic_one, Polynomial.monic_one, by rw [h1, mul_one], Or.inr (by simp)⟩
  · obtain ⟨A, B, hA, hB, hAB, h_poly_coeff_nonneg, hB0⟩ := h h1
    exact ⟨A, B, hA, hB, hAB, Or.inl ⟨Nat.pos_of_ne_zero h_poly_coeff_nonneg, Nat.pos_of_ne_zero hB0⟩⟩

theorem monic_factorization_implies_not_irreducible {P A B : Polynomial R} (hA : A.Monic) (hB : B.Monic) (hAB : A *
    B = P)
    (h : (0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0) : ¬Irreducible P := by
  have hP : P.Monic := hAB ▸ hA.mul hB
  rw [hP.irreducible_iff_natDegree]
  rintro ⟨h1, h2⟩
  rcases h with ⟨ha, hb⟩ | h
  · rcases h2 A B hA hB hAB with h | h <;> omega
  · exact h1 (Polynomial.eq_one_of_monic_natDegree_zero hP (by rw [← hAB, hA.natDegree_mul hB, h]))

end epi_spec_lifting_property

section good_hypothesis
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {D : ℕ}

def mono (e : σ → Fin (D + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => (e s : ℕ)

omit [DecidableEq σ] in
theorem mono_injective : Function.Injective (mono : (σ → Fin (D + 1)) → σ →₀ ℕ) := fun e e' h =>
  funext fun s => Fin.ext (by simpa [mono] using congrArg (fun d : σ →₀ ℕ => d s) h)

theorem mv_poly_sum_monomial_decomp {T : Type*} [CommRing T] (P : MvPolynomial σ T) (hP : P.totalDegree ≤ D) :
    ∑ e : σ → Fin (D + 1), MvPolynomial.monomial (mono e) (P.coeff (mono e)) = P := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : ∀ s, m s ≤ D
  · have mem_map_witness : mono (fun s => (⟨m s, Nat.lt_succ_of_le (hm s)⟩ : Fin (D + 1))) = m := by
      ext s; simp [mono]
    rw [Finset.sum_eq_single (fun s => (⟨m s, Nat.lt_succ_of_le (hm s)⟩ : Fin (D + 1)))]
    · rw [mem_map_witness]; simp
    · intro e _ he
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (mono_injective (h.trans mem_map_witness.symm)) he
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at hm
    obtain ⟨s, hs⟩ := hm
    have h0 : P.coeff m = 0 := by
      by_contra h
      have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h)
      have h2 : m s ≤ m.sum fun _ e => e := by
        by_cases eval_homogeneous_scaling_integral_nullstellensatz : s ∈ m.support
        · exact Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) eval_homogeneous_scaling_integral_nullstellensatz
        · rw [Finsupp.notMem_support_iff.1 eval_homogeneous_scaling_integral_nullstellensatz]; exact Nat.zero_le _
      omega
    rw [h0]
    exact Finset.sum_eq_zero fun e _ => by split_ifs with h <;> simp [h, h0]

def build_monic_poly {T : Type*} [CommRing T] (d : ℕ) (c : Fin d → (σ → Fin (D + 1)) → T) :
    Polynomial (MvPolynomial σ T) :=
  Polynomial.X ^ d + ∑ j : Fin d,
    Polynomial.C (∑ e : σ → Fin (D + 1),
        MvPolynomial.monomial (mono e) (c j e)) * Polynomial.X ^ (j : ℕ)

theorem build_monic_poly_map {T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (d : ℕ)
    (c : Fin d → (σ → Fin (D + 1)) → T) :
    (build_monic_poly d c).map (MvPolynomial.map f) = build_monic_poly d fun j e => f (c j e) := by
  simp [build_monic_poly, Polynomial.map_sum, MvPolynomial.map_monomial]

theorem build_monic_poly_monic {T : Type*} [CommRing T] [Nontrivial T] (d : ℕ) (c : Fin d → (σ → Fin (D +
    1)) → T) :
    (build_monic_poly d c).Monic ∧ (build_monic_poly d c).natDegree = d := by
  have hlt := Polynomial.degree_sum_fin_lt fun j : Fin d => ∑ e : σ → Fin (D + 1),
      MvPolynomial.monomial (mono e) (c j e)
  refine ⟨Polynomial.monic_X_pow_add hlt, ?_⟩
  rw [build_monic_poly, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

theorem monic_poly_eq_build {T : Type*} [CommRing T] {A : Polynomial (MvPolynomial σ T)} (hA : A.Monic)
    (hD : ∀ j, (A.coeff j).totalDegree ≤ D) :
    A = build_monic_poly (D := D) A.natDegree fun j e => (A.coeff j).coeff (mono e) := by
  conv_lhs => rw [hA.as_sum]
  rw [build_monic_poly, Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (∑ e : σ → Fin (D + 1),
    MvPolynomial.monomial (mono e) ((A.coeff j).coeff (mono e))) * Polynomial.X ^ j)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mv_poly_sum_monomial_decomp _ (hD j)]

end good_hypothesis

abbrev spec (σ : Type*) {k : Type*} [CommRing k] (ω : k) : MvPolynomial (Option σ) ℤ →+*
    MvPolynomial σ k :=
  (MvPolynomial.aeval fun o : Option σ => o.elim (MvPolynomial.C ω) (MvPolynomial.X : σ →
      MvPolynomial σ k)).toRingHom

section System
variable (σ : Type) [Fintype σ] [DecidableEq σ] (D a b : ℕ)

abbrev variable_index_type_monic_factorization_degree_bounds : Type := Option ((Fin a × (σ → Fin (D + 1))) ⊕ (Fin b × (σ → Fin (D + 1))))

def poly_a : Polynomial (MvPolynomial σ (MvPolynomial (variable_index_type_monic_factorization_degree_bounds σ D a b) ℤ)) :=
  build_monic_poly a fun j e => MvPolynomial.X (some (Sum.inl (j, e)))

def poly_b : Polynomial (MvPolynomial σ (MvPolynomial (variable_index_type_monic_factorization_degree_bounds σ D a b) ℤ)) :=
  build_monic_poly b fun j e => MvPolynomial.X (some (Sum.inr (j, e)))

variable {σ D a b}

abbrev spec_nested : MvPolynomial (Option σ) ℤ →+* MvPolynomial σ (MvPolynomial (variable_index_type_monic_factorization_degree_bounds σ D a b) ℤ) :=
  (MvPolynomial.aeval fun o : Option σ => o.elim (MvPolynomial.C (MvPolynomial.X none))
      MvPolynomial.X).toRingHom

def codimension_irreducible_component_dimension_3 (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Polynomial (MvPolynomial σ (MvPolynomial
    (variable_index_type_monic_factorization_degree_bounds σ D a b) ℤ)) :=
  W.map spec_nested - poly_a σ D a b * poly_b σ D a b

def delta_support_pairs (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Finset (Σ _ : ℕ, σ →₀ ℕ) :=
  let Δ := codimension_irreducible_component_dimension_3 (D := D) (a := a) (b := b) W
  Δ.support.sigma fun i => (Δ.coeff i).support

def eqns (Φ : Polynomial ℤ) (W : Polynomial (MvPolynomial (Option σ) ℤ)) :
    Option (delta_support_pairs (D := D) (a := a) (b := b) W) → MvPolynomial (variable_index_type_monic_factorization_degree_bounds σ D a b) ℤ
  | none => Polynomial.aeval (MvPolynomial.X none) Φ
  | some x => ((codimension_irreducible_component_dimension_3 W).coeff x.1.1).coeff x.1.2

theorem equation_system_satisfaction_iff {L : Type*} [CommRing L] (Φ : Polynomial ℤ) (W : Polynomial (MvPolynomial
    (Option σ) ℤ))
    (y : variable_index_type_monic_factorization_degree_bounds σ D a b → L) :
    (∀ x, MvPolynomial.aeval y (eqns Φ W x) = 0) ↔ Polynomial.aeval (y none) Φ = 0 ∧
      W.map (spec σ (y none)) = build_monic_poly a (fun j e => y (some (Sum.inl (j, e)))) *
        build_monic_poly b (fun j e => y (some (Sum.inr (j, e)))) := by
  classical
  set P := build_monic_poly (D := D) a (fun j e => y (some (Sum.inl (j, e)))) *
    build_monic_poly (D := D) b (fun j e => y (some (Sum.inr (j, e))))
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (codimension_irreducible_component_dimension_3 (D := D) (a := a) (b := b) W).map (MvPolynomial.map (MvPolynomial.aeval
      y).toRingHom) =
      W.map (spec σ (y none)) - P := by
    have e : (MvPolynomial.map (MvPolynomial.aeval y).toRingHom).comp spec_nested = spec σ (y none) :=
      MvPolynomial.ringHom_ext (fun r => by simp) (fun o => by cases o <;> simp)
    rw [codimension_irreducible_component_dimension_3, Polynomial.map_sub, Polynomial.map_mul, poly_a, poly_b, build_monic_poly_map, build_monic_poly_map,
      Polynomial.map_map, e]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, P]
  have h_deg : ∀ i m,
      MvPolynomial.aeval y (((codimension_irreducible_component_dimension_3 (D := D) (a := a) (b := b) W).coeff i).coeff m) =
      ((W.map (spec σ (y none)) - P).coeff i).coeff m := by
    intro i m
    rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, Polynomial.coeff_map, MvPolynomial.coeff_map]
    rfl
  have hΦ : MvPolynomial.aeval y (eqns (D := D) (a := a) (b := b) Φ W none) = Polynomial.aeval (y
      none) Φ := by
    change MvPolynomial.aeval y (Polynomial.aeval (MvPolynomial.X none) Φ) = _
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  constructor
  · intro h
    refine ⟨hΦ ▸ h none, ?_⟩
    rw [← sub_eq_zero]
    ext i m
    suffices MvPolynomial.aeval y (((codimension_irreducible_component_dimension_3 (D := D) (a := a) (b := b) W).coeff i).coeff m) = 0 by
      rw [h_deg] at this; simpa using this
    by_cases hx : (⟨i, m⟩ : Σ _ : ℕ, σ →₀ ℕ) ∈ delta_support_pairs (D := D) (a := a) (b := b) W
    · exact h (some ⟨_, hx⟩)
    · have h0 : ((codimension_irreducible_component_dimension_3 (D := D) (a := a) (b := b) W).coeff i).coeff m = 0 := by
        by_contra kernel_nonzero
        apply hx
        rw [delta_support_pairs, Finset.mem_sigma]
        exact ⟨Polynomial.mem_support_iff.2 fun h => kernel_nonzero (by rw [h]; simp),
            MvPolynomial.mem_support_iff.2 kernel_nonzero⟩
      rw [h0, map_zero]
  · rintro ⟨h1, h2⟩ (_ | ⟨⟨i, m⟩, _⟩)
    · rw [hΦ, h1]
    · change MvPolynomial.aeval y (((codimension_irreducible_component_dimension_3 W).coeff i).coeff m) = 0
      rw [h_deg, h2, sub_self]
      simp

end System

section approximation_condition_weighted_triple_approximation
variable {σ : Type} {U : Type*}

theorem natAbs_coeff_bound_via_eval (u : U) (P : MvPolynomial (Option σ) ℤ) :
    mv_coeff_sum (mv_coeff_sum Int.natAbs) (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) P : MvPolynomial σ (MvPolynomial U
          ℤ)) ≤
      ∑ d ∈ P.support, (P.coeff d).natAbs := by
  have h1 := int_natAbs_is_valuation.sigma_fst_is_type_fn (σ := U)
  refine (h1.sigma_fst_is_type_fn (σ := σ)).aeval_mvpolynomial_bound_by_coeff_sum _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (norm_C_le_nat_abs h1.zero _).trans (mv_variable_total_degree_le_one rfl (by simp) u)
    | some s => exact mv_variable_total_degree_le_one h1.zero h1.one_le s
  · have e : ((c : MvPolynomial σ (MvPolynomial U ℤ))) = MvPolynomial.C (MvPolynomial.C c) := by
      simp
    rw [eq_intCast, e]
    exact (norm_C_le_nat_abs h1.zero _).trans (norm_C_le_nat_abs rfl c)

theorem totalDegree_bound_via_eval (u : U) (P : MvPolynomial (Option σ) ℤ) :
    mv_coeff_sup MvPolynomial.totalDegree (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) P : MvPolynomial σ (MvPolynomial U
          ℤ)) ≤
      P.totalDegree := by
  have d1 := totalDegree_is_valuation (R := ℤ) (σ := U)
  refine (d1.sigma_fst_is_type_fn (σ := σ)).aeval_mvpolynomial_bound_by_coeff_sum _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (mv_valuation_le_const d1.zero _).trans ((MvPolynomial.totalDegree_X u).le)
    | some s => exact (mv_valuation_le_X d1.zero d1.one s).trans (Nat.zero_le _)
  · have e : ((c : MvPolynomial σ (MvPolynomial U ℤ))) = MvPolynomial.C (MvPolynomial.C c) := by
      simp
    rw [eq_intCast, e]
    exact Nat.le_zero.1 ((mv_valuation_le_const d1.zero _).trans (MvPolynomial.totalDegree_C c).le)

theorem coeff_sum_bound_polynomial {g : ℕ} (u : U) (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW :
    bounded_univariate_poly_of_mv g W) :
    mv_poly_eval_sup (mv_coeff_sum (mv_coeff_sum Int.natAbs)) (W.map (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) :
        MvPolynomial (Option σ) ℤ →ₐ[ℤ] MvPolynomial σ (MvPolynomial U ℤ)).toRingHom) ≤
      (W.natDegree + 1) * 2 ^ g := by
  have h2 := (int_natAbs_is_valuation.sigma_fst_is_type_fn (σ := U)).sigma_fst_is_type_fn (σ := σ)
  rw [poly_coeff_sum_extend_support h2.zero ((Polynomial.support_map_subset _ _).trans
    Polynomial.supp_subset_range_natDegree_succ)]
  calc _ ≤ ∑ i ∈ Finset.range (W.natDegree + 1), 2 ^ g := Finset.sum_le_sum fun i _ => by
        rw [Polynomial.coeff_map]; exact (natAbs_coeff_bound_via_eval u _).trans (hW.2 i).2
    _ = (W.natDegree + 1) * 2 ^ g := by simp

theorem totalDegree_bound_polynomial {g : ℕ} (u : U) (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW :
    bounded_univariate_poly_of_mv g W) :
    poly_coeff_sup (mv_coeff_sup MvPolynomial.totalDegree) (W.map (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) :
        MvPolynomial (Option σ) ℤ →ₐ[ℤ] MvPolynomial σ (MvPolynomial U ℤ)).toRingHom) ≤ g := by
  have d2 := (totalDegree_is_valuation (R := ℤ) (σ := U)).sigma_fst_is_type_fn (σ := σ)
  refine (poly_max_coeff_le_iff d2.zero).2 fun i => ?_
  rw [Polynomial.coeff_map]
  exact (totalDegree_bound_via_eval u _).trans (hW.2 i).1

variable [Fintype σ] [DecidableEq σ] {D : ℕ}

theorem coeff_sum_bound_linear_form (d : ℕ) (c : Fin d → (σ → Fin (D + 1)) → U) :
    mv_poly_eval_sup (mv_coeff_sum (mv_coeff_sum Int.natAbs)) (build_monic_poly (D := D) d fun j e => (MvPolynomial.X (c j e) :
        MvPolynomial U ℤ)) ≤
      1 + d * (D + 1) ^ Fintype.card σ := by
  have h1 := int_natAbs_is_valuation.sigma_fst_is_type_fn (σ := U)
  have h2 := h1.sigma_fst_is_type_fn (σ := σ)
  have h3 := h2.height_aeval_T
  have h_pow_bound_13 : ∀ n, mv_poly_eval_sup (mv_coeff_sum (mv_coeff_sum Int.natAbs))
      (Polynomial.X ^ n : Polynomial (MvPolynomial σ (MvPolynomial U ℤ))) ≤ 1 := fun n =>
    (h3.two_pow_q_le_C _ n).trans (pow_le_one₀ (Nat.zero_le _) (valuation_le_X_nonarchimedean_valuation_structures h2.zero h2.one_le))
  have h_deg : ∀ j, mv_coeff_sum (mv_coeff_sum Int.natAbs) (∑ e : σ → Fin (D + 1),
      MvPolynomial.monomial (mono e) (MvPolynomial.X (c j e) : MvPolynomial U ℤ)) ≤ (D + 1) ^
          Fintype.card σ := by
    intro j
    refine (h2.norm_finset_sum_le_padic_norm_bounds_and_embeddings _ _).trans ?_
    calc _ ≤ ∑ _e : σ → Fin (D + 1), 1 := Finset.sum_le_sum fun e _ =>
          (mv_monomial_total_degree_le_coeff h1.zero _ _).trans (mv_variable_total_degree_le_one rfl (by simp) _)
      _ = (D + 1) ^ Fintype.card σ := by simp
  rw [build_monic_poly]
  refine (h3.add_le _ _).trans (Nat.add_le_add (h_pow_bound_13 d) ((h3.norm_finset_sum_le_padic_norm_bounds_and_embeddings _ _).trans ?_))
  calc _ ≤ ∑ _j : Fin d, (D + 1) ^ Fintype.card σ := Finset.sum_le_sum fun j _ =>
        (h3.mul_le _ _).trans ((Nat.mul_le_mul ((valuation_le_const h2.zero _).trans (h_deg j)) (h_pow_bound_13
            _)).trans
          (by rw [mul_one]))
    _ = d * (D + 1) ^ Fintype.card σ := by simp

theorem totalDegree_bound_linear_form (d : ℕ) (c : Fin d → (σ → Fin (D + 1)) → U) :
    poly_coeff_sup (mv_coeff_sup MvPolynomial.totalDegree)
      (build_monic_poly (D := D) d fun j e => (MvPolynomial.X (c j e) : MvPolynomial U ℤ)) ≤ 1 := by
  have d1 := totalDegree_is_valuation (R := ℤ) (σ := U)
  have d2 := d1.sigma_fst_is_type_fn (σ := σ)
  have d3 := d2.height_aeval_T
  have h_pow_bound_13 : ∀ n, poly_coeff_sup (mv_coeff_sup MvPolynomial.totalDegree)
      (Polynomial.X ^ n : Polynomial (MvPolynomial σ (MvPolynomial U ℤ))) ≤ 0 := fun n =>
    (d3.two_pow_q_le_C _ n).trans (by rw [Nat.le_zero.1 (degree_valuation_le_X d2.zero d2.one), mul_zero])
  rw [build_monic_poly]
  refine (d3.add_le _ _).trans (max_le ((h_pow_bound_13 d).trans (Nat.zero_le _)) (d3.norm_finset_sum_le_padic_norm_bounds_and_embeddings _ _ fun j _ =>
      ?_))
  refine (d3.mul_le _ _).trans ?_
  rw [Nat.le_zero.1 (h_pow_bound_13 _), Nat.add_zero]
  exact (degree_valuation_le_const d2.zero _).trans (d2.norm_finset_sum_le_padic_norm_bounds_and_embeddings _ _ fun e _ =>
    (mv_monomial_max_coeff_le_coeff d1.zero _ _).trans (MvPolynomial.totalDegree_X _).le)

end approximation_condition_weighted_triple_approximation

section h_section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {D a b : ℕ}

theorem coeff_sum_bound_delta {g : ℕ} (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW : bounded_univariate_poly_of_mv g W) :
    mv_poly_eval_sup (mv_coeff_sum (mv_coeff_sum Int.natAbs)) (codimension_irreducible_component_dimension_3 (D := D) (a := a) (b := b) W) ≤ (W.natDegree +
        1) * 2 ^ g +
      (1 + a * (D + 1) ^ Fintype.card σ) * (1 + b * (D + 1) ^ Fintype.card σ) := by
  have h3 := ((int_natAbs_is_valuation.sigma_fst_is_type_fn (σ := variable_index_type_monic_factorization_degree_bounds σ D a b)).sigma_fst_is_type_fn (σ := σ)).height_aeval_T
  rw [codimension_irreducible_component_dimension_3]
  exact (h3.norm_sub_le_of_le_padic_norm_bounds_and_embeddings _ _).trans (Nat.add_le_add (coeff_sum_bound_polynomial _ W hW)
    ((h3.mul_le _ _).trans (Nat.mul_le_mul (coeff_sum_bound_linear_form _ _) (coeff_sum_bound_linear_form _ _))))

theorem totalDegree_bound_delta {g : ℕ} (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW : bounded_univariate_poly_of_mv g W) :
    poly_coeff_sup (mv_coeff_sup MvPolynomial.totalDegree) (codimension_irreducible_component_dimension_3 (D := D) (a := a) (b := b) W) ≤ g + 2 := by
  have d3 := ((totalDegree_is_valuation (R := ℤ) (σ := variable_index_type_monic_factorization_degree_bounds σ D a b)).sigma_fst_is_type_fn (σ := σ)).height_aeval_T
  rw [codimension_irreducible_component_dimension_3]
  refine (d3.norm_sub_le_of_le_padic_norm_bounds_and_embeddings _ _).trans (max_le ((totalDegree_bound_polynomial _ W hW).trans (Nat.le_add_right _ _)) ?_)
  exact (d3.mul_le _ _).trans ((Nat.add_le_add (totalDegree_bound_linear_form _ _) (totalDegree_bound_linear_form _ _)).trans (by
      omega))

theorem support_card_bound_delta (W : Polynomial (MvPolynomial (Option σ) ℤ)) :
    (delta_support_pairs (D := D) (a := a) (b := b) W).card ≤
      mv_poly_eval_sup (mv_coeff_sum (mv_coeff_sum Int.natAbs)) (codimension_irreducible_component_dimension_3 (D := D) (a := a) (b := b) W) := by
  have hpos : ∀ x : MvPolynomial (variable_index_type_monic_factorization_degree_bounds σ D a b) ℤ,
      x ≠ 0 → 1 ≤ mv_coeff_sum Int.natAbs x := fun x hx =>
    (Finset.card_pos.2 (MvPolynomial.support_nonempty.2 hx)).trans_le
      (support_card_le_total_degree (fun c hc => Int.natAbs_pos.2 hc) x)
  rw [delta_support_pairs, Finset.card_sigma, mv_poly_eval_sup]
  exact Finset.sum_le_sum fun i _ => support_card_le_total_degree hpos _

theorem equation_totalDegree_and_coeff_bound {g : ℕ} (Φ : Polynomial ℤ) (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW :
    bounded_univariate_poly_of_mv g W)
    (h_nat_degree_le : Φ.natDegree ≤ g) (forall_degree_cond : ∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) (x) :
    (eqns (D := D) (a := a) (b := b) Φ W x).totalDegree ≤ g + 2 ∧
      mv_coeff_sum Int.natAbs (eqns (D := D) (a := a) (b := b) Φ W x) ≤ (g + 1) * 2 ^ g +
        (1 + a * (D + 1) ^ Fintype.card σ) * (1 + b * (D + 1) ^ Fintype.card σ) := by
  have h1 := int_natAbs_is_valuation.sigma_fst_is_type_fn (σ := variable_index_type_monic_factorization_degree_bounds σ D a b)
  have d1 := totalDegree_is_valuation (R := ℤ) (σ := variable_index_type_monic_factorization_degree_bounds σ D a b)
  have e : ∀ c : ℤ,
      algebraMap ℤ (MvPolynomial (variable_index_type_monic_factorization_degree_bounds σ D a b) ℤ) c = MvPolynomial.C c := fun c => by
    rw [eq_intCast]; simp
  have hc : ∀ c : ℤ,
      mv_coeff_sum Int.natAbs (algebraMap ℤ (MvPolynomial (variable_index_type_monic_factorization_degree_bounds σ D a b) ℤ) c) ≤ c.natAbs := fun c =>
      by
    rw [e]; exact norm_C_le_nat_abs rfl c
  rcases x with _ | ⟨⟨i, m⟩, _⟩
  · refine ⟨(d1.aeval_polynomial_bound_by_coeff_sum _ (MvPolynomial.totalDegree_X _).le (fun c => by
      rw [eq_intCast, show ((c : MvPolynomial (variable_index_type_monic_factorization_degree_bounds σ D a b) ℤ)) = MvPolynomial.C c by simp,
        MvPolynomial.totalDegree_C]) Φ).trans (by omega), ?_⟩
    refine (h1.aeval_polynomial_bound_by_coeff_sum _ (mv_variable_total_degree_le_one rfl (by simp) _) hc Φ).trans (le_trans ?_
        (Nat.le_add_right _ _))
    calc _ ≤ ∑ _i ∈ Finset.range (Φ.natDegree + 1), 2 ^ g := Finset.sum_le_sum fun i _ => forall_degree_cond i
      _ = (Φ.natDegree + 1) * 2 ^ g := by simp
      _ ≤ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (by omega)
  · have d2 := d1.sigma_fst_is_type_fn (σ := σ)
    have hn := hW.1
    refine ⟨le_trans ((mv_max_coeff_le_iff d1.zero).1 ((poly_max_coeff_le_iff d2.zero).1 (totalDegree_bound_delta W hW) i)
        m) le_rfl, ?_⟩
    refine (coeff_le_coeff_sum_nonarchimedean_valuation_structures h1.zero _ m).trans ((coeff_val_le_degree h1.sigma_fst_is_type_fn.zero _ i).trans ((coeff_sum_bound_delta W
        hW).trans ?_))
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

end h_section

end monic_factorization_degree_bounds
end bounded_height_framework_2.bounded_integral_presentation
