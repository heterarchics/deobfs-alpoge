import Proofs.schanuel_transfer_property
import Proofs.mv_poly_l1_norm

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results
open bounded_height_framework MvPolynomial NumberField _root_.diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition
open Fintype (card)

namespace valuation_evaluation_growth

section Point
variable {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.ring_hom_extension_data K F)

theorem val_finite_eq_eval (y : z.A) : z.val y = z.φ y := by
  simp [bounded_height_framework.V.ring_hom_extension_data.val]

theorem val_zero_gray_code_binary_enumeration_2 : z.val 0 = 0 := by
  simpa using val_finite_eq_eval z 0

theorem val_mul_degree_bound {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y * y') =
    z.val y * z.val y' := by
  have h := val_finite_eq_eval z (⟨y, hy⟩ * ⟨y', hy'⟩)
  rw [map_mul, ← val_finite_eq_eval, ← val_finite_eq_eval] at h
  exact h

variable [Algebra F K] (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)

def eval_two_hom_mixed_vars {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    MvPolynomial (γ ⊕ σ) ℤ →+* z.A :=
  eval₂Hom (Int.castRingHom z.A) (Sum.elim (fun k => ⟨algebraMap F K (c k), (hF _).1⟩) fun i =>
      ⟨u i, hu i⟩)

def eval_hom_to_A {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) : MvPolynomial σ F →+* z.A :=
  eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hF f).1) fun i => ⟨u i, hu i⟩

include hF

theorem subtype_comp_eval_two_hom {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (eval_two_hom_mixed_vars z hF c u hu) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [eval_two_hom_mixed_vars, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
  · rintro (k | i) <;> simp [eval_two_hom_mixed_vars, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]

theorem phi_comp_eval_two_hom {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (eval_two_hom_mixed_vars z hF c u hu) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [eval_two_hom_mixed_vars, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
  · rintro (k | i)
    · simp only [eval_two_hom_mixed_vars, RingHom.comp_apply, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← val_finite_eq_eval]
      exact (hF _).2
    · simp only [eval_two_hom_mixed_vars, RingHom.comp_apply, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, coe_eval₂Hom, eval₂_X, Sum.elim_inr,
          Function.comp_apply]
      rw [← val_finite_eq_eval]

theorem subtype_comp_eval_hom {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (eval_hom_to_A z hF u hu) = (aeval u).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f; simp [eval_hom_to_A]
  · intro i; simp [eval_hom_to_A]

theorem phi_comp_single_type_eval {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (eval_hom_to_A z hF u hu) = (aeval (z.val ∘ u)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f
    simp only [eval_hom_to_A, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← val_finite_eq_eval]
    exact (hF f).2
  · intro i
    simp only [eval_hom_to_A, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_X, Function.comp_apply]
    rw [← val_finite_eq_eval]

theorem mixed_eval_in_A_and_val_commutes {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c) u
        P) =
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (z.val ∘ u) P := by
  have e1 : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c) u P = (eval_two_hom_mixed_vars z hF c u hu P : K) :=
    (RingHom.congr_fun (subtype_comp_eval_two_hom z hF c u hu) P).symm
  refine ⟨e1 ▸ (eval_two_hom_mixed_vars z hF c u hu P).2, ?_⟩
  rw [e1, val_finite_eq_eval, ← RingHom.comp_apply, phi_comp_eval_two_hom z hF c u hu]

theorem poly_eval_in_A_and_val_commutes {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K}
    (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    polynomial_eval_via_hom (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (polynomial_eval_via_hom (algebraMap F K ∘ c) u Θ q) = polynomial_eval_via_hom c (z.val ∘ u)
          (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (eval_two_hom_mixed_vars z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c) u)
      Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← subtype_comp_eval_two_hom z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← phi_comp_eval_two_hom z hF c u hu]
    · simp [ψ, val_finite_eq_eval z ⟨Θ, hΘ⟩]
  have e1 : polynomial_eval_via_hom (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1
      q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, val_finite_eq_eval, ← RingHom.comp_apply, h2]
  rfl

theorem poly_eval2_in_A_and_val_commutes {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val
          y) := by
  let ψ := Polynomial.eval₂RingHom (eval_hom_to_A z hF u hu) ⟨y, hy⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (aeval u).toRingHom y := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (subtype_comp_eval_hom z hF u hu) p
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (aeval (z.val ∘ u)).toRingHom (z.val y) := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (phi_comp_single_type_eval z hF u hu) p
    · simp [ψ, val_finite_eq_eval z ⟨y, hy⟩]
  have e1 : R.eval₂ (aeval u).toRingHom y = (ψ R : K) := (RingHom.congr_fun h1 R).symm
  refine ⟨e1 ▸ (ψ R).2, ?_⟩
  rw [e1, val_finite_eq_eval, ← RingHom.comp_apply, h2]
  rfl

end Point

section section_main
variable {γ σ F : Type} [Field F]

theorem eval_split_vars_eq_aeval {S : Type} [CommRing S] (c : γ → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x P = aeval (Sum.elim c x) P := by
  rw [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, aeval_def, algebraMap_int_eq]
  rfl

theorem eval_rename_composition_valuation_evaluation_growth {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (rename (Sum.map j id) P) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (c
        ∘ j) x P := by
  rw [eval_split_vars_eq_aeval, eval_split_vars_eq_aeval, aeval_rename, Sum.elim_comp_map]
  rfl

theorem subst_then_aeval_eq_eval {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (height_bound_framework_3.recursive_height_bound_chain.subst c P) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [height_bound_framework_3.recursive_height_bound_chain.subst, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
  | add p q hp hq => simp only [height_bound_framework_3.recursive_height_bound_chain.subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [height_bound_framework_3.recursive_height_bound_chain.subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]

theorem aeval_subst_equals_eval_same_field (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (height_bound_framework_3.recursive_height_bound_chain.subst c P) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c u P :=
  subst_then_aeval_eq_eval c u P

theorem subst_map_coefficients {K : Type} [Field K] [Algebra F K] (c : γ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    height_bound_framework_3.recursive_height_bound_chain.subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K)
        (height_bound_framework_3.recursive_height_bound_chain.subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [height_bound_framework_3.recursive_height_bound_chain.subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [height_bound_framework_3.recursive_height_bound_chain.subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [height_bound_framework_3.recursive_height_bound_chain.subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp

theorem vanishes_under_algebra_map_substitution {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι)
    (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => height_bound_framework_3.recursive_height_bound_chain.subst (algebraMap F K ∘ c) (ρ i)) x) :
        jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => height_bound_framework_3.recursive_height_bound_chain.subst c (ρ i)) x := by
  simpa only [jacobian_nondegeneracy_algebraic_independence_bounding, subst_map_coefficients, pderiv_map, MvPolynomial.aeval_map_algebraMap] using h

end section_main

section section_scope
variable {γ ι F : Type} [Field F] {s : ℕ} (e : Fin s ↪ ι)

def index (t : Finset.univ.map e) : Fin s := (Finset.mem_map.1 t.2).choose

theorem index_left_inverse (t : Finset.univ.map e) : e (index e t) = t := (Finset.mem_map.1 t.2).choose_spec.2

def sum_type_reassoc : γ ⊕ Option (Finset.univ.map e) → Option (γ ⊕ Fin s) :=
  Sum.elim (fun k => some (.inl k)) fun o => o.elim none fun t => some (.inr (index e t))

def eval_gamma_coeffs {σ : Type} (c : γ → F) : MvPolynomial (γ ⊕ σ) ℤ →+* MvPolynomial σ F :=
  (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom

def convert_to_univariate (c : γ → F) (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) :
    Polynomial (MvPolynomial (Fin s) F) :=
  (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (sum_type_reassoc e) P)).map (eval_gamma_coeffs c)

theorem aeval_subst_eval2_commute {L : Type} [CommRing L] [Algebra F L] (c : γ → F)
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (y : L) (w : Fin s → L) :
    aeval (fun o => o.elim y fun t => w (index e t)) (height_bound_framework_3.recursive_height_bound_chain.subst c P) =
        (convert_to_univariate e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [height_bound_framework_3.recursive_height_bound_chain.subst, convert_to_univariate, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [height_bound_framework_3.recursive_height_bound_chain.subst, map_add, Polynomial.map_add, Polynomial.eval₂_add,
        convert_to_univariate] at hp hq ⊢;
        rw [hp, hq]
  | mul_X p n hp =>
    simp only [height_bound_framework_3.recursive_height_bound_chain.subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul,
        convert_to_univariate] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [sum_type_reassoc, eval_gamma_coeffs, optionEquivLeft_X_some]
    · simp [sum_type_reassoc, eval_gamma_coeffs, optionEquivLeft_X_none]
    · simp [sum_type_reassoc, eval_gamma_coeffs, optionEquivLeft_X_some]

end section_scope

section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}

theorem rational_predicate_monotone {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : small_height_root_exists d r t)
    (hd : d ≤ d')
    (hr : r ≤ r') : small_height_root_exists d' r' t :=
  let ⟨H, h0, total_coeff_degree, hc, boolean_component_weight⟩ := h
  ⟨H, h0, total_coeff_degree.trans hd, fun α => (hc α).trans hr, boolean_component_weight⟩

theorem approximation_from_vanishing_polynomial (relation : polynomial_nonvanishing_bound_algebraic_independence_height_bounds_2) (z : bounded_height_framework.V.ring_hom_extension_data K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι)
    (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : main_estimates_and_descent g P) (hP0 :
        height_bound_framework_3.recursive_height_bound_chain.subst c P ≠ 0)
    (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval
        (fun o => o.elim y fun t => x' t) (height_bound_framework_3.recursive_height_bound_chain.subst c P) = 0) :
    small_height_root_exists g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
  classical
  set approximation_transfer_3 := convert_to_univariate e c P with hPf
  have hw : (fun o : Option (Finset.univ.map e) => o.elim y fun t => (x' ∘ e) (index e t)) =
      fun o => o.elim y fun t => x' t := by
    funext o
    cases o with
    | none => rfl
    | some t => simp [index_left_inverse]
  have hgen : approximation_transfer_3.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hPf, ← aeval_subst_eval2_commute, hw]
    exact hrel
  have kernel_nonzero : approximation_transfer_3 ≠ 0 := by
    intro h0
    apply hP0
    have h1 := aeval_subst_eval2_commute e c P (L := MvPolynomial (Option (Finset.univ.map e)) F)
        (X none)
      (fun i => X (some ⟨e i, Finset.mem_map_of_mem e (Finset.mem_univ i)⟩))
    have hX : (fun o : Option (Finset.univ.map e) => o.elim (X none) fun t =>
        (X (some ⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩) :
          MvPolynomial (Option (Finset.univ.map e)) F)) = X := by
      funext o
      cases o with
      | none => rfl
      | some t =>
        have ht : (⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩ :
            Finset.univ.map e) = t :=
          Subtype.ext (index_left_inverse e t)
        simp only [Option.elim_some, ht]
    rw [hX, aeval_X_left_apply] at h1
    rw [h1, ← hPf, h0, Polynomial.eval₂_zero]
  set k := approximation_transfer_3.natTrailingDegree with hk
  obtain ⟨R, hR⟩ : Polynomial.X ^ k ∣ approximation_transfer_3 :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have transition_matrix_existence : approximation_transfer_3.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr kernel_nonzero
  have r_nonneg : R.coeff 0 = approximation_transfer_3.coeff k := by
    have h := Polynomial.coeff_X_pow_mul R k 0
    rw [zero_add] at h
    rw [hR, h]
  have eval_zero_2 : R.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hgen
    exact (mul_eq_zero.mp hgen).resolve_left (pow_ne_zero _ hy0)
  obtain ⟨-, complex_sign_to_zmod2⟩ := poly_eval2_in_A_and_val_commutes z hF (x' ∘ e) (fun i => (hx _).1) hy R
  have hxe : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  rw [eval_zero_2, val_zero_gray_code_binary_enumeration_2, hxe, hyv, Polynomial.eval₂_at_zero, r_nonneg] at complex_sign_to_zmod2
  set q := (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (sum_type_reassoc e) P)).coeff k
  have hq : approximation_transfer_3.coeff k = height_bound_framework_3.recursive_height_bound_chain.subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.option_equiv_preserves_property_polynomial_norm_height_bounds
      (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves hP _)).2
      k) ?_ ?_
  · rw [← hq]
    exact transition_matrix_existence
  · rw [← hq]
    simpa using complex_sign_to_zmod2.symm

end Relation

section Bounds
variable {a : ℕ} {G : ℕ → ℕ}

theorem grow_cubic_lower_bound (hG : dominates_tower a G) (b : ℕ) : (a + b + 2) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  exact Nat.pow_le_pow_right (by omega)
    (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem nonstrict_growth (hG : dominates_tower a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by norm_num) _) (grow_cubic_lower_bound hG b)

theorem iterate_nonnegative (hG : dominates_tower a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((nonstrict_growth hG _).trans' (by omega))

theorem iterate_monotone_in_index (hG : dominates_tower a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤
    G^[j] b' := by
  refine (Monotone.iterate hG.1 i hb).trans ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact Monotone.iterate hG.1 i (iterate_nonnegative hG d b')

theorem growth_function_lower_bound_valuation_evaluation_growth (hG : dominates_tower a G) {A B M : ℕ} (hA : A ≤ M + 1) (hB : B ≤ M) : A * (1 + B * B) ≤
    G M := by
  refine le_trans ?_ (grow_cubic_lower_bound hG M)
  have h1 : A * (1 + B * B) ≤ (M + 1) * (1 + M * M) := Nat.mul_le_mul hA (by nlinarith)
  refine h1.trans (le_trans ?_ (Nat.pow_le_pow_left (by omega : M + 2 ≤ a + M + 2) 3))
  ring_nf
  nlinarith

theorem real_inequality_growth {A B M : ℕ} {S C Y : ℝ} (hS : 0 ≤ S) (hY : 0 ≤ Y) (hC : C ≤ B * (B * (1 + S)))
    (hM : A * (1 + B * B) ≤ M) : A * (1 + C + Y) ≤ M * (1 + S + Y) := by
  have hM' : (A : ℝ) * (1 + B * B) ≤ M := by exact_mod_cast hM
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h0 : 0 ≤ (A : ℝ) * (S + B * B * Y) := by positivity
  calc (A : ℝ) * (1 + C + Y) ≤ A * (1 + B * (B * (1 + S)) + Y) := by gcongr
    _ ≤ A * (1 + B * B) * (1 + S + Y) := by nlinarith
    _ ≤ M * (1 + S + Y) := mul_le_mul_of_nonneg_right hM' (by positivity)

end Bounds

section Model
variable {F : Type} [Field F]

theorem poly_height_le_mono {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : bounded_univariate_poly_of_mv g q) : bounded_univariate_poly_of_mv g' q :=
  ⟨hq.1.trans h, fun k => height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 h (hq.2 k)⟩

theorem ideal_bound_monotone {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : number_field_height_closure.recursive_system_structure γ s Φ
    Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (boolean_component_weight : is_basis_x g 𝓜 I) : is_basis_x g' 𝓜 I :=
  ⟨boolean_component_weight.1, boolean_component_weight.2.1, boolean_component_weight.2.2.1.trans h, height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 h boolean_component_weight.2.2.2.1,
      poly_height_le_mono h boolean_component_weight.2.2.2.2.1,
    fun f => poly_height_le_mono h (boolean_component_weight.2.2.2.2.2.1 f), fun β =>
        height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 h (boolean_component_weight.2.2.2.2.2.2 β)⟩

theorem height_nonneg_valuation_evaluation_and_growth_bounds [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem algebraic_independence_bound_valuation_evaluation_growth {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : main_estimates_and_descent N θ) (slope_eq_lambda : bounded_univariate_poly_of_mv N el) (hdl : main_estimates_and_descent N dl) {v : F}
    (hD : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ e) dl ≠ 0)
    (boolean_component_weight : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ e) dl * v = polynomial_eval_via_hom c (x ∘ e) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x θ) el)
                              :
    bounded_rational_expression ((N + 1) ^ 2) (Sum.elim c x) v := by
  have h_aeval_eq_4 : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ e) P := by
    intro P
    rw [aeval_rename, eval_split_vars_eq_aeval, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom =
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ e) :=
    RingHom.ext fun P => by simpa using h_aeval_eq_4 P
  have total_coeff_degree := slope_eq_lambda.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 ?_ (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.sum_polynomial_norm_height_bounds
        _ _ fun i hi =>
      height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (?_ : N + i * N ≤ N + N * N)
          (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves
              (slope_eq_lambda.2 i) _) (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.power_height_bound hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2
      (by nlinarith) (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves hdl _)
  · rw [h_aeval_eq_4]
    exact hD
  · rw [h_aeval_eq_4, boolean_component_weight]
    unfold polynomial_eval_via_hom
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← eval_split_vars_eq_aeval]

end Model

end valuation_evaluation_growth

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results
