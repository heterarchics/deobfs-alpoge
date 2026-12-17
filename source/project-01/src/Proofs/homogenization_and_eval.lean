module
public import Proofs.polynomial_ideal_vanishing
public import Proofs.gaussian_theta_homogeneous
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.polynomial_ideal_vanishing

open MvPolynomial

section system_height_transfer

variable {ι R : Type} [CommRing R]

def homogenize_mvpoly (i₀ : ι) (N : ℕ) (P : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ d ∈ Finset.range (N + 1), X i₀ ^ (N - d) * homogeneousComponent d P

theorem homogenization_is_homogeneous_polynomial_ideal_vanishing (i₀ : ι) (N : ℕ) (P : MvPolynomial ι R) :
    (homogenize_mvpoly i₀ N P).IsHomogeneous N := by
  apply IsHomogeneous.sum
  intro d hd
  have hd' : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have h := (isHomogeneous_X_pow i₀ (N - d)).mul (homogeneousComponent_isHomogeneous d P)
  rwa [Nat.sub_add_cancel hd'] at h

theorem aeval_reindex_scaling {S : Type} [CommRing S] [Algebra R S] (i₀ : ι) {N : ℕ} {P : MvPolynomial ι R}
    (hN : P.totalDegree ≤ N) (v : ι → S) (ratio_le_sum_cross : v i₀ = 1) : aeval v (homogenize_mvpoly i₀ N P) = aeval v P := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  simp only [homogenize_mvpoly, map_sum, map_mul, map_pow, aeval_X, ratio_le_sum_cross, one_pow, one_mul]
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hN), Finset.sum_eq_zero (s := Finset.Ico _ _), add_zero]
  intro d hd
  rw [homogeneousComponent_eq_zero d P (by simp at hd; omega), map_zero]

theorem map_commutes_homogeneous_component_polynomial_ideal_vanishing {R' : Type} [CommRing R'] (f : R →+* R') (d : ℕ) (P : MvPolynomial ι R) :
    map f (homogeneousComponent d P) = homogeneousComponent d (map f P) := by
  ext m
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

theorem ring_map_commutes_with_polynomial_reindex {R' : Type} [CommRing R'] (f : R →+* R') (i₀ : ι) (N : ℕ) (P : MvPolynomial ι R) :
    map f (homogenize_mvpoly i₀ N P) = homogenize_mvpoly i₀ N (map f P) := by
  simp only [homogenize_mvpoly, map_sum, map_mul, map_pow, map_X, map_commutes_homogeneous_component_polynomial_ideal_vanishing]

end system_height_transfer

section Cone

variable {ι : Type}

theorem coeff_eval2_eq_eval2_homogeneous_component {L E : Type} [CommRing L] [CommRing E] (f : L →+* E) (v : ι → E) (P : MvPolynomial ι L)
    (d : ℕ) : (eval₂ (Polynomial.C.comp f) (fun c => Polynomial.X * Polynomial.C (v c)) P).coeff d =
      eval₂ f v (homogeneousComponent d P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    have hP : homogeneousComponent d (monomial m r) = if m.degree = d then monomial m r else 0 := by
      ext n
      rw [coeff_homogeneousComponent, coeff_monomial]
      by_cases hmn : m = n
      · subst hmn
        by_cases h : m.degree = d <;> simp [h, coeff_monomial]
      · by_cases h : m.degree = d <;> simp [h, hmn, coeff_monomial]
    have total_coeff_degree : m.degree = ∑ i ∈ m.support, m i := rfl
    have H_product_rule : (m.prod fun c e => (Polynomial.X * Polynomial.C (v c)) ^ e) =
        Polynomial.C (m.prod fun c e => v c ^ e) * Polynomial.X ^ m.degree := by
      simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Polynomial.C_pow,
        ← map_prod, total_coeff_degree]
      ring
    rw [hP, eval₂_monomial, H_product_rule, RingHom.comp_apply, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    by_cases h : m.degree = d
    · rw [if_pos h.symm, if_pos h, eval₂_monomial]
    · rw [if_neg (Ne.symm h), if_neg h, eval₂_zero]
  | add p q hp hq => simp only [eval₂_add, Polynomial.coeff_add, hp, hq, map_add]

theorem eval2_vanishes_iff_in_ideal {L E : Type} [Field L] [Field E] (f : L →+* E) (v : ι → E)
    (I : Ideal (MvPolynomial ι L)) (hhom : ∀ P ∈ I, ∀ d, homogeneousComponent d P ∈ I)
    (hrel : ∀ P d, P.IsHomogeneous d → (eval₂ f v P = 0 ↔ P ∈ I)) (P : MvPolynomial ι L) :
    eval₂ ((algebraMap E (RatFunc E)).comp f) (fun c => RatFunc.X * algebraMap E (RatFunc E) (v c)) P = 0 ↔
      P ∈ I := by
  classical
  set Q := eval₂ (Polynomial.C.comp f) (fun c => Polynomial.X * Polynomial.C (v c)) P with hQ
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : eval₂ ((algebraMap E (RatFunc E)).comp f) (fun c => RatFunc.X * algebraMap E (RatFunc E) (v c)) P =
      algebraMap (Polynomial E) (RatFunc E) Q := by
    rw [hQ, eval₂_comp_left]
    congr 1
    funext c
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    exact mul_comm _ _
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, map_eq_zero_iff _ (RatFunc.algebraMap_injective E)]
  constructor
  · intro h0
    rw [← sum_homogeneousComponent P]
    refine Ideal.sum_mem _ fun d _ => (hrel _ d (homogeneousComponent_isHomogeneous d P)).1 ?_
    rw [← coeff_eval2_eq_eval2_homogeneous_component, ← hQ, h0, Polynomial.coeff_zero]
  · intro hP
    ext d
    rw [Polynomial.coeff_zero, hQ, coeff_eval2_eq_eval2_homogeneous_component]
    exact (hrel _ d (homogeneousComponent_isHomogeneous d P)).2 (hhom P hP d)

end Cone

section Constants

variable {ι : Type}

theorem fixed_by_automorphisms_implies_in_intermediate_field (L : IntermediateField ℚ dual_algebraic_closure_Q) (c : dual_algebraic_closure_Q)
    (h : ∀ σ : dual_algebraic_closure_Q ≃ₐ[ℚ] dual_algebraic_closure_Q, (∀ l ∈ L, σ l = l) → σ c = c) : c ∈ L := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  exact h σ fun l hl => by simpa using (mem_fixingSubgroup_iff _).1 hσ l hl

theorem ideal_span_stable_under_ring_hom (L : IntermediateField ℚ dual_algebraic_closure_Q) (G : Set (MvPolynomial ι dual_algebraic_closure_Q)) (hG : ∀ P ∈ G, ∀ m, P.coeff m ∈ L)
    (σ : dual_algebraic_closure_Q →+* dual_algebraic_closure_Q) (hσ : ∀ l ∈ L, σ l = l) : ∀ P ∈ Ideal.span G, map σ P ∈ Ideal.span G := by
  intro P hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    have h : map σ P = P := by
      ext m
      rw [coeff_map, hσ _ (hG P hP m)]
    rw [h]
    exact Ideal.subset_span hP
  | zero => rw [map_zero]; exact zero_mem _
  | add P Q _ _ hP hQ => rw [map_add]; exact add_mem hP hQ
  | smul a P _ hP => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hP

theorem quotient_coefficient_in_intermediate_field {E : Type} [Field E] [Algebra dual_algebraic_closure_Q E] (L : IntermediateField ℚ dual_algebraic_closure_Q) (x : ι → E) (i₀ : ι)
    (hx₀ : x i₀ = 1) (I : Ideal (MvPolynomial ι dual_algebraic_closure_Q)) (hI : ∀ P d, P.IsHomogeneous d → (aeval x P = 0 ↔ P ∈ I))
    (hstab : ∀ σ : dual_algebraic_closure_Q →+* dual_algebraic_closure_Q, (∀ l ∈ L, σ l = l) → ∀ P ∈ I, map σ P ∈ I) (r s : MvPolynomial ι L) (c : dual_algebraic_closure_Q)
    (hs : aeval x (map (algebraMap L dual_algebraic_closure_Q) s) ≠ 0)
    (h : aeval x (map (algebraMap L dual_algebraic_closure_Q) r) = algebraMap dual_algebraic_closure_Q E c * aeval x (map (algebraMap L dual_algebraic_closure_Q) s)) :
    c ∈ L := by
  classical
  set a := algebraMap L dual_algebraic_closure_Q
  set P : MvPolynomial ι dual_algebraic_closure_Q := map a r - C c * map a s with h_p_def_4
  have hP0 : aeval x P = 0 := by simp [h_p_def_4, h, aeval_C]
  set N := P.totalDegree
  have hH : homogenize_mvpoly i₀ N P ∈ I :=
    (hI _ N (homogenization_is_homogeneous_polynomial_ideal_vanishing i₀ N P)).1 (by rw [aeval_reindex_scaling i₀ le_rfl x hx₀, hP0])
  apply fixed_by_automorphisms_implies_in_intermediate_field L c
  intro σ hσ
  have hσ' : ∀ l ∈ L, (σ : dual_algebraic_closure_Q →+* dual_algebraic_closure_Q) l = l := hσ
  have hstab_applied := hstab _ hσ' _ hH
  rw [ring_map_commutes_with_polynomial_reindex] at hstab_applied
  have total_coeff_degree : (map (σ : dual_algebraic_closure_Q →+* dual_algebraic_closure_Q) P).totalDegree ≤ N :=
    totalDegree_le_of_support_subset (support_map_subset _ _)
  have h0 := (hI _ N (homogenization_is_homogeneous_polynomial_ideal_vanishing i₀ N _)).2 hstab_applied
  rw [aeval_reindex_scaling i₀ total_coeff_degree x hx₀] at h0
  have sigma_a_def : (σ : dual_algebraic_closure_Q →+* dual_algebraic_closure_Q).comp a = a := by
    ext l
    exact hσ l l.2
  have map_sigma_eq : map (σ : dual_algebraic_closure_Q →+* dual_algebraic_closure_Q) P = map a r - C (σ c) * map a s := by
    simp only [h_p_def_4, map_sub, map_mul, map_C, map_map, sigma_a_def]
    rfl
  rw [map_sigma_eq] at h0
  simp only [map_sub, map_mul, aeval_C] at h0
  rw [h] at h0
  have h1 : (algebraMap dual_algebraic_closure_Q E c - algebraMap dual_algebraic_closure_Q E (σ c)) * aeval x (map a s) = 0 := by
    rw [← h0]
    ring
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact ((algebraMap dual_algebraic_closure_Q E).injective (sub_eq_zero.1 h2)).symm
  · exact absurd h2 hs

end Constants

section Field

def ring_hom_preimage_of_surjective_restriction {L E F : Type} [Field L] [Field E] [Field F] [Algebra L F] (e : E →+* F) (K : IntermediateField L F)
    (hK : ∀ k : K, ∃ a, e a = k) : K →+* E where
  toFun k := (hK k).choose
  map_one' := e.injective (by rw [(hK 1).choose_spec, map_one]; rfl)
  map_mul' k l := e.injective (by rw [map_mul, (hK _).choose_spec, (hK _).choose_spec, (hK _).choose_spec]; rfl)
  map_zero' := e.injective (by rw [(hK 0).choose_spec, map_zero]; rfl)
  map_add' k l := e.injective (by rw [map_add, (hK _).choose_spec, (hK _).choose_spec, (hK _).choose_spec]; rfl)

theorem ring_hom_preimage_left_inverse {L E F : Type} [Field L] [Field E] [Field F] [Algebra L F] (e : E →+* F) (K : IntermediateField L F)
    (hK : ∀ k : K, ∃ a, e a = k) (k : K) : e (ring_hom_preimage_of_surjective_restriction e K hK k) = k :=
  (hK k).choose_spec

end Field

section Relations

variable [Algebra dual_algebraic_closure_Q ℂ] {g M : ℕ}

theorem vanishing_ideal_membership_transfer (τ : Matrix (Fin g) (Fin g) ℂ) {L : Type} [Field L] (a : L →+* dual_algebraic_closure_Q)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    P ∈ extended_vanishing_ideal L ((algebraMap dual_algebraic_closure_Q ℂ).comp a) τ M ↔
      map a P ∈ extended_vanishing_ideal dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q ℂ) τ M := by
  simp only [extended_vanishing_ideal, RingHom.mem_ker, coe_eval₂Hom, eval₂_map, RingHom.comp_assoc]

theorem vanishing_ideal_over_intermediate_field (τ : Matrix (Fin g) (Fin g) ℂ) (L : IntermediateField ℚ dual_algebraic_closure_Q)
    (G : Set (MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q))
    (hgen : Ideal.span G = extended_vanishing_ideal dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q ℂ) τ M)
    (hC : extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M ≤
      Ideal.map (map (algebraMap dual_algebraic_closure_Q ℂ)) (extended_vanishing_ideal dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q ℂ) τ M))
    (hG : ∀ P ∈ G, ∀ m, P.coeff m ∈ L) :
    ideal_base_change_property L ((algebraMap dual_algebraic_closure_Q ℂ).comp (algebraMap L dual_algebraic_closure_Q)) τ M := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap]
    simp only [extended_vanishing_ideal, RingHom.mem_ker, coe_eval₂Hom, eval₂_map, RingHom.comp_id] at hP ⊢
    exact hP
  · refine hC.trans ?_
    rw [← hgen, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨P, hP, rfl⟩
    have h_deg : (P.coeffs : Set dual_algebraic_closure_Q) ⊆ Set.range (algebraMap L dual_algebraic_closure_Q) := by
      intro c hc
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, hG P hP m⟩, rfl⟩
    obtain ⟨P', rfl⟩ := mem_range_map_iff_coeffs_subset.2 h_deg
    rw [map_map]
    apply Ideal.mem_map_of_mem
    rw [vanishing_ideal_membership_transfer, ← hgen]
    exact Ideal.subset_span hP

end Relations

theorem dual_prop_c_under_ideal_containment_conjecture (hgen : ideal_containment_conjecture) : dual_implication_to_approximation_by_number_field := by
  intro h_cone_admissibility h_forall_i_4 _ g M hM τ hEven hτ E _ _ x hx hg S
  classical
  obtain ⟨kernel_nonzero, -, -, h_second_component_20, -, hdiff⟩ := h_cone_admissibility g M hM τ hEven hτ
  have gen_result := hgen g M τ hg hM hτ kernel_nonzero h_second_component_20 fun c => (hdiff c).1
  obtain ⟨G, hG⟩ : (extended_vanishing_ideal dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q ℂ) τ M).FG := IsNoetherian.noetherian _
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : derivation_rank_kernel_structure g M → dual_algebraic_closure_Q, proportional_to_embedding (algebraMap dual_algebraic_closure_Q ℂ) (theta_series_zero_linear_term M τ) y₀ := by
    obtain ⟨y₀, hy₀⟩ := hτ.2 M 0 hM
    have hper : affine_transform τ 0 = 0 := by
      funext j
      simp [affine_transform, Matrix.mulVec, dotProduct]
    rw [hper] at hy₀
    exact ⟨y₀, hy₀⟩
  obtain ⟨κ, hκ⟩ := hy₀
  obtain ⟨h_q_4, h_36⟩ : ∃ ζ : dual_algebraic_closure_Q, IsPrimitiveRoot ζ (M ^ 2) := by
    haveI : NeZero ((M ^ 2 : ℕ) : dual_algebraic_closure_Q) := ⟨by exact_mod_cast (pow_pos hM 2).ne'⟩
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (M ^ 2) dual_algebraic_closure_Q)
      (by rw [Polynomial.degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 (pow_pos hM 2)).ne')
    exact ⟨ζ, Polynomial.isRoot_cyclotomic_iff.1 hζ⟩
  have hrep : ∀ e : E, ∃ r t : MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q, e = aeval x r / aeval x t := fun e =>
    (IntermediateField.mem_adjoin_range_iff (F := dual_algebraic_closure_Q) x e).1 (hx.1 ▸ IntermediateField.mem_top)
  choose num den hnd using hrep
  let T : Finset dual_algebraic_closure_Q := G.biUnion coeffs ∪ Finset.univ.image y₀ ∪ {h_q_4} ∪
    S.biUnion fun e => (num e).coeffs ∪ (den e).coeffs
  let L : IntermediateField ℚ dual_algebraic_closure_Q := IntermediateField.adjoin ℚ (T : Set dual_algebraic_closure_Q)
  haveI : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin fun c _ => Algebra.IsIntegral.isIntegral c
  haveI : NumberField L := {}
  have hT : ∀ c ∈ T, c ∈ L := fun c hc => IntermediateField.subset_adjoin ℚ _ hc
  have h_coeff_in_l : ∀ P : MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q, (∀ c ∈ P.coeffs, c ∈ T) → ∀ m, P.coeff m ∈ L := by
    intro P hP m
    by_cases h0 : P.coeff m = 0
    · rw [h0]
      exact zero_mem _
    · exact hT _ (hP _ (coeff_mem_coeffs m h0))
  have hlift : ∀ P : MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q, (∀ m, P.coeff m ∈ L) →
      ∃ P' : MvPolynomial (derivation_rank_kernel_structure g M) L, map (algebraMap L dual_algebraic_closure_Q) P' = P := by
    intro P hP
    have h_deg : (P.coeffs : Set dual_algebraic_closure_Q) ⊆ Set.range (algebraMap L dual_algebraic_closure_Q) := by
      intro c hc
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, hP m⟩, rfl⟩
    exact mem_range_map_iff_coeffs_subset.2 h_deg
  have bound_result_2 : ∀ P ∈ (G : Set (MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q)), ∀ m, P.coeff m ∈ L := fun P hP =>
    h_coeff_in_l P fun c hc => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨P, hP, hc⟩)))
  letI ratfunc_algebra : Algebra L (RatFunc E) :=
    ((algebraMap E (RatFunc E)).comp ((algebraMap dual_algebraic_closure_Q E).comp (algebraMap L dual_algebraic_closure_Q))).toAlgebra
  let ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] RatFunc E :=
    aeval fun c => RatFunc.X * algebraMap E (RatFunc E) (x c)
  have hcone : kernel_equals_evaluation_ideal L ((algebraMap dual_algebraic_closure_Q ℂ).comp (algebraMap L dual_algebraic_closure_Q)) τ M (RatFunc E) ρ := by
    ext P
    rw [RingHom.mem_ker]
    refine eval2_vanishes_iff_in_ideal ((algebraMap dual_algebraic_closure_Q E).comp (algebraMap L dual_algebraic_closure_Q)) x _ ?_ ?_ P
    · intro P hP d
      exact homogeneous_component_in_ideal_gaussian_theta_transformations_3 g M hg L _ τ hτ.1 P hP d
    · intro P d h_divides_2
      rw [vanishing_ideal_membership_transfer, ← hx.2.2 _ d (h_divides_2.map _), aeval_def, eval₂_map]
  have h_ratio_in_oval : ∀ c, ρ (X c) / ρ (X (zero_cocycle hM)) = algebraMap E (RatFunc E) (x c) := by
    intro c
    simp only [ρ, aeval_X, hx.2.1, map_one, mul_one]
    exact mul_div_cancel_left₀ _ RatFunc.X_ne_zero
  have hi : (fun c => ρ (X c) / ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : derivation_rank_kernel_structure g M))) =
      fun c => algebraMap E (RatFunc E) (x c) := funext h_ratio_in_oval
  have intermediate_field_ratio : ∀ k ∈ intermediate_field_from_ratio hM ρ, ∃ r t : MvPolynomial (derivation_rank_kernel_structure g M) L,
      k = algebraMap E (RatFunc E) (eval₂ ((algebraMap dual_algebraic_closure_Q E).comp (algebraMap L dual_algebraic_closure_Q)) x r) /
        algebraMap E (RatFunc E) (eval₂ ((algebraMap dual_algebraic_closure_Q E).comp (algebraMap L dual_algebraic_closure_Q)) x t) := by
    intro k hk
    rw [intermediate_field_from_ratio, hi] at hk
    obtain ⟨r, t, rfl⟩ := (IntermediateField.mem_adjoin_range_iff (F := L) _ k).1 hk
    refine ⟨r, t, ?_⟩
    rw [aeval_def, aeval_def, eval₂_comp_left, eval₂_comp_left]
    rfl
  have hK : ∀ k : intermediate_field_from_ratio hM ρ, ∃ b, algebraMap E (RatFunc E) b = k := by
    rintro ⟨k, hk⟩
    obtain ⟨r, t, rfl⟩ := intermediate_field_ratio k hk
    exact ⟨_, map_div₀ _ _ _⟩
  let ψ : intermediate_field_from_ratio hM ρ →+* E := ring_hom_preimage_of_surjective_restriction (algebraMap E (RatFunc E)) _ hK
  have hψ : ∀ k, algebraMap E (RatFunc E) (ψ k) = k := ring_hom_preimage_left_inverse _ _ hK
  have h_row_update_smooth : ψ.comp (algebraMap L (intermediate_field_from_ratio hM ρ)) = (algebraMap dual_algebraic_closure_Q E).comp (algebraMap L dual_algebraic_closure_Q) := by
    ext l
    apply (algebraMap E (RatFunc E)).injective
    rw [RingHom.comp_apply, hψ]
    rfl
  have h_psi_inclusion_eq : ∀ c, ψ (normalized_evaluation hM ρ c) = x c := by
    intro c
    apply (algebraMap E (RatFunc E)).injective
    rw [hψ]
    exact h_ratio_in_oval c
  have h_psi_exists_3 : ∀ P : MvPolynomial (derivation_rank_kernel_structure g M) L,
      ψ (aeval (normalized_evaluation hM ρ) P) = eval₂ ((algebraMap dual_algebraic_closure_Q E).comp (algebraMap L dual_algebraic_closure_Q)) x P := by
    intro P
    rw [aeval_def, eval₂_comp_left, h_row_update_smooth]
    congr 1
    funext c
    exact h_psi_inclusion_eq c
  have proper_flat_cover : proper_flat_pullback_cover_structure (algebraMap L dual_algebraic_closure_Q) ψ := by
    refine h_forall_i_4 L (intermediate_field_from_ratio hM ρ) E (algebraMap L dual_algebraic_closure_Q) ψ ?_ h_row_update_smooth ?_
    · intro k hk
      have hint : IsIntegral dual_algebraic_closure_Q (ψ k) := by
        obtain ⟨p, pm_intertwining_2, hp⟩ := hk
        refine ⟨p.map (algebraMap L dual_algebraic_closure_Q), pm_intertwining_2.map _, ?_⟩
        rw [Polynomial.eval₂_map, ← h_row_update_smooth, ← Polynomial.hom_eval₂, hp, map_zero]
      obtain ⟨c, hc⟩ : ψ k ∈ (algebraMap dual_algebraic_closure_Q E).range :=
        minpoly.mem_range_of_degree_eq_one (A := dual_algebraic_closure_Q) (x := ψ k)
          (IsAlgClosed.degree_eq_one_of_irreducible dual_algebraic_closure_Q (minpoly.irreducible hint))
      obtain ⟨r, t, monic_root_height_bound⟩ := intermediate_field_ratio k k.2
      have h_psi_eval : ψ k = eval₂ ((algebraMap dual_algebraic_closure_Q E).comp (algebraMap L dual_algebraic_closure_Q)) x r /
          eval₂ ((algebraMap dual_algebraic_closure_Q E).comp (algebraMap L dual_algebraic_closure_Q)) x t := by
        apply (algebraMap E (RatFunc E)).injective
        rw [hψ, map_div₀]
        exact monic_root_height_bound
      by_cases ht : eval₂ ((algebraMap dual_algebraic_closure_Q E).comp (algebraMap L dual_algebraic_closure_Q)) x t = 0
      · rw [ht, div_zero] at h_psi_eval
        exact ⟨0, ψ.injective (by rw [h_psi_eval, map_zero, map_zero])⟩
      · have supported_by_k : c ∈ L := by
          refine quotient_coefficient_in_intermediate_field L x (zero_cocycle hM) hx.2.1 _ (fun P d hP => hx.2.2 P d hP) ?_ r t c ?_ ?_
          · intro σ hσ P hP
            rw [← hG] at hP ⊢
            exact ideal_span_stable_under_ring_hom L _ bound_result_2 σ hσ P hP
          · rwa [aeval_def, eval₂_map]
          · rw [aeval_def, eval₂_map, aeval_def, eval₂_map]
            exact ((eq_div_iff ht).1 (hc.trans h_psi_eval)).symm
        refine ⟨⟨c, supported_by_k⟩, ψ.injective ?_⟩
        rw [← RingHom.comp_apply ψ, h_row_update_smooth]
        exact hc
    · rw [eq_top_iff, ← hx.1]
      apply IntermediateField.adjoin_le_iff.2
      rintro _ ⟨c, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨normalized_evaluation hM ρ c, h_psi_inclusion_eq c⟩
  have hS : (S : Set E) ⊆ Set.range ψ := by
    intro e he
    have hmem : ∀ c ∈ (num e).coeffs ∪ (den e).coeffs, c ∈ T := fun c hc =>
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, hc⟩)
    obtain ⟨r, hr⟩ := hlift _ (h_coeff_in_l _ fun c hc => hmem c (Finset.mem_union_left _ hc))
    obtain ⟨t, ht⟩ := hlift _ (h_coeff_in_l _ fun c hc => hmem c (Finset.mem_union_right _ hc))
    refine ⟨aeval (normalized_evaluation hM ρ) r / aeval (normalized_evaluation hM ρ) t, ?_⟩
    rw [map_div₀, h_psi_exists_3, h_psi_exists_3]
    conv_rhs => rw [hnd e, ← hr, ← ht, aeval_def, eval₂_map, aeval_def, eval₂_map]
  have h_mem_l : h_q_4 ∈ L := hT _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have hyL : ∀ c, y₀ c ∈ L := fun c =>
    hT _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ c)))))
  refine ⟨L, inferInstance, inferInstance, algebraMap L dual_algebraic_closure_Q, fun c => ⟨y₀ c, hyL c⟩, RatFunc E, inferInstance,
    ratfunc_algebra, ρ, ψ, ⟨κ, hκ⟩, ⟨⟨h_q_4, h_mem_l⟩, IsPrimitiveRoot.of_map_of_injective (f := algebraMap L dual_algebraic_closure_Q) h_36
      (algebraMap L dual_algebraic_closure_Q).injective⟩,
    vanishing_ideal_over_intermediate_field τ L _ hG gen_result bound_result_2, hcone, proper_flat_cover, hS, h_psi_inclusion_eq⟩

end bounded_height_framework_2.gaussian_theta_transformations.Dual.polynomial_ideal_vanishing

namespace bounded_height_framework_2.gaussian_theta_transformations.Dual

public theorem unconditional_dual_prop_c : dual_implication_to_approximation_by_number_field :=
  polynomial_ideal_vanishing.dual_prop_c_under_ideal_containment_conjecture polynomial_ideal_vanishing.main_dual_theorem

end bounded_height_framework_2.gaussian_theta_transformations.Dual
