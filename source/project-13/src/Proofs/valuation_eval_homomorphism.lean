import Proofs.irreducible_factor_vanishing
import Proofs.mv_polynomial_l1_norm

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.graded_valuation_witt_vectors bounded_height_framework.V.integral_over_ideal
  bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst existence_of_specialized_valuation_extension)
open bounded_height_framework.V.height_bound_framework_2 (valuation_ring_closed_under_inverses)
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open Fintype (card)

namespace valuation_evaluation_growth

section Point
variable {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F)

theorem val_finite_eq_eval (y : z.A) : z.val y = z.φ y := by
  simp [valuation_data_diophantine_approximation_framework_2.val]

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

theorem subtype_comp_eval_sum_hom {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (eval_two_hom_mixed_vars z hF c u hu) = eval_split_vars_hom (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [eval_two_hom_mixed_vars, eval_split_vars_hom]
  · rintro (k | i) <;> simp [eval_two_hom_mixed_vars, eval_split_vars_hom]

theorem phi_comp_construction {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (eval_two_hom_mixed_vars z hF c u hu) = eval_split_vars_hom c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [eval_two_hom_mixed_vars, eval_split_vars_hom]
  · rintro (k | i)
    · simp only [eval_two_hom_mixed_vars, RingHom.comp_apply, eval_split_vars_hom, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← val_finite_eq_eval]
      exact (hF _).2
    · simp only [eval_two_hom_mixed_vars, RingHom.comp_apply, eval_split_vars_hom, coe_eval₂Hom, eval₂_X, Sum.elim_inr,
          Function.comp_apply]
      rw [← val_finite_eq_eval]

theorem subtype_comp_eval_hom {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (eval_hom_to_A z hF u hu) = (aeval u).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f; simp [eval_hom_to_A]
  · intro i; simp [eval_hom_to_A]

theorem phi_comp_aeval {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (eval_hom_to_A z hF u hu) = (aeval (z.val ∘ u)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f
    simp only [eval_hom_to_A, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,
      aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← val_finite_eq_eval]
    exact (hF f).2
  · intro i
    simp only [eval_hom_to_A, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,
      aeval_X, Function.comp_apply]
    rw [← val_finite_eq_eval]

theorem aeval_subst_commutes_with_valuation {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    eval_split_vars_hom (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (eval_split_vars_hom (algebraMap F K ∘ c) u P) =
        eval_split_vars_hom c (z.val ∘ u) P := by
  have e1 : eval_split_vars_hom (algebraMap F K ∘ c) u P = (eval_two_hom_mixed_vars z hF c u hu P : K) :=
    (RingHom.congr_fun (subtype_comp_eval_sum_hom z hF c u hu) P).symm
  refine ⟨e1 ▸ (eval_two_hom_mixed_vars z hF c u hu P).2, ?_⟩
  rw [e1, val_finite_eq_eval, ← RingHom.comp_apply, phi_comp_construction z hF c u hu]

theorem iterated_eval_subst_commutes_with_valuation {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K}
    (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    poly_eval_via_split_hom (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (poly_eval_via_split_hom (algebraMap F K ∘ c) u Θ q) = poly_eval_via_split_hom c (z.val ∘ u) (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (eval_two_hom_mixed_vars z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (eval_split_vars_hom (algebraMap F K ∘ c) u) Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← subtype_comp_eval_sum_hom z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (eval_split_vars_hom c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← phi_comp_construction z hF c u hu]
    · simp [ψ, val_finite_eq_eval z ⟨Θ, hΘ⟩]
  have e1 : poly_eval_via_split_hom (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1 q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, val_finite_eq_eval, ← RingHom.comp_apply, h2]
  rfl

theorem eval2_poly_over_mv_poly_in_A {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val y) := by
  let ψ := Polynomial.eval₂RingHom (eval_hom_to_A z hF u hu) ⟨y, hy⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (aeval u).toRingHom y := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (subtype_comp_eval_hom z hF u hu) p
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (aeval (z.val ∘ u)).toRingHom (z.val y) := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (phi_comp_aeval z hF u hu) p
    · simp [ψ, val_finite_eq_eval z ⟨y, hy⟩]
  have e1 : R.eval₂ (aeval u).toRingHom y = (ψ R : K) := (RingHom.congr_fun h1 R).symm
  refine ⟨e1 ▸ (ψ R).2, ?_⟩
  rw [e1, val_finite_eq_eval, ← RingHom.comp_apply, h2]
  rfl

end Point

section section_main_2
variable {γ σ F : Type} [Field F]

theorem aeval_split_sum_elim {S : Type} [CommRing S] (c : γ → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    eval_split_vars_hom c x P = aeval (Sum.elim c x) P := by
  rw [eval_split_vars_hom, aeval_def, algebraMap_int_eq]
  rfl

theorem rename_compat_valuation_evaluation_and_growth_bounds {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : eval_split_vars_hom c x (rename (Sum.map j id) P) = eval_split_vars_hom (c ∘ j) x P := by
  rw [aeval_split_sum_elim, aeval_split_sum_elim, aeval_rename, Sum.elim_comp_map]
  rfl

theorem aeval_subst_composition {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = eval_split_vars_hom (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [subst, eval_split_vars_hom]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [eval_split_vars_hom]

theorem aeval_subst_eq_F (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = eval_split_vars_hom c u P :=
  aeval_subst_composition c u P

theorem subst_map_commute {K : Type} [Field K] [Algebra F K] (c : γ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K) (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp

theorem root_transfer_along_algebra_map {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι)
    (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : independent_extension_on_complement T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x) :
        independent_extension_on_complement T (fun i => subst c (ρ i)) x := by
  simpa only [independent_extension_on_complement, subst_map_commute, pderiv_map, MvPolynomial.aeval_map_algebraMap] using h

end section_main_2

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

theorem aeval_subst_option_elim_eval2 {L : Type} [CommRing L] [Algebra F L] (c : γ → F)
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (y : L) (w : Fin s → L) :
    aeval (fun o => o.elim y fun t => w (index e t)) (subst c P) =
        (convert_to_univariate e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, convert_to_univariate, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [subst, map_add, Polynomial.map_add, Polynomial.eval₂_add, convert_to_univariate] at hp hq ⊢;
        rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, convert_to_univariate] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [sum_type_reassoc, eval_gamma_coeffs, optionEquivLeft_X_some]
    · simp [sum_type_reassoc, eval_gamma_coeffs, optionEquivLeft_X_none]
    · simp [sum_type_reassoc, eval_gamma_coeffs, optionEquivLeft_X_some]

end section_scope

section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}

theorem number_field_bound_monotone {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : height_bound_exists_diophantine_approximation_framework_2 d r t)
    (hd : d ≤ d')
    (hr : r ≤ r') : height_bound_exists_diophantine_approximation_framework_2 d' r' t :=
  let ⟨H, h0, total_coeff_degree, hc, boolean_component_weight⟩ := h
  ⟨H, h0, total_coeff_degree.trans hd, fun α => (hc α).trans hr, boolean_component_weight⟩

theorem height_bound_from_vanishing_subst (relation : degree_bound_property_auxiliary_vanishing_and_main_results) (z : valuation_data_diophantine_approximation_framework_2 K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι)
    (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : main_estimates_and_descent g P) (hP0 : subst c P ≠ 0)
    (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval (fun o => o.elim y fun t => x' t) (subst c P) = 0) :
    height_bound_exists_diophantine_approximation_framework_2 g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
  classical
  set approximation_transfer_3 := convert_to_univariate e c P with hPf
  have hw : (fun o : Option (Finset.univ.map e) => o.elim y fun t => (x' ∘ e) (index e t)) =
      fun o => o.elim y fun t => x' t := by
    funext o
    cases o with
    | none => rfl
    | some t => simp [index_left_inverse]
  have hgen : approximation_transfer_3.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hPf, ← aeval_subst_option_elim_eval2, hw]
    exact hrel
  have kernel_nonzero : approximation_transfer_3 ≠ 0 := by
    intro h0
    apply hP0
    have h1 := aeval_subst_option_elim_eval2 e c P (L := MvPolynomial (Option (Finset.univ.map e)) F)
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
  have eval_zero_3 : R.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hgen
    exact (mul_eq_zero.mp hgen).resolve_left (pow_ne_zero _ hy0)
  obtain ⟨-, complex_sign_to_zmod2⟩ := eval2_poly_over_mv_poly_in_A z hF (x' ∘ e) (fun i => (hx _).1) hy R
  have hxe : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  rw [eval_zero_3, val_zero_gray_code_binary_enumeration_2, hxe, hyv, Polynomial.eval₂_at_zero, r_nonneg] at complex_sign_to_zmod2
  set q := (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (sum_type_reassoc e) P)).coeff k
  have hq : approximation_transfer_3.coeff k = subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((height_option_equiv (height_rename_preserves hP _)).2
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

theorem g_dominates_b_under (hG : dominates_tower a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by norm_num) _) (grow_cubic_lower_bound hG b)

theorem iterate_grow_increasing (hG : dominates_tower a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((g_dominates_b_under hG _).trans' (by omega))

theorem iterated_map_zero_monotone_iterate (hG : dominates_tower a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤
    G^[j] b' := by
  refine (Monotone.iterate hG.1 i hb).trans ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact Monotone.iterate hG.1 i (iterate_grow_increasing hG d b')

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
  ⟨hq.1.trans h, fun k => height_le_mono h (hq.2 k)⟩

theorem ideal_property_monotone {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : auxiliary_structure_system_frame γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (boolean_component_weight : is_basis_x g 𝓜 I) : is_basis_x g' 𝓜 I :=
  ⟨boolean_component_weight.1, boolean_component_weight.2.1, boolean_component_weight.2.2.1.trans h, height_le_mono h boolean_component_weight.2.2.2.1, poly_height_le_mono h boolean_component_weight.2.2.2.2.1,
    fun f => poly_height_le_mono h (boolean_component_weight.2.2.2.2.2.1 f), fun β => height_le_mono h (boolean_component_weight.2.2.2.2.2.2 β)⟩

theorem height_nonneg_valuation_evaluation_and_growth_bounds [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem algebraic_integer_height_bound_valuation_evaluation_and_growth_bounds {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : main_estimates_and_descent N θ) (slope_eq_lambda : bounded_univariate_poly_of_mv N el) (hdl : main_estimates_and_descent N dl) {v : F}
    (hD : eval_split_vars_hom c (x ∘ e) dl ≠ 0)
    (boolean_component_weight : eval_split_vars_hom c (x ∘ e) dl * v = poly_eval_via_split_hom c (x ∘ e) (eval_split_vars_hom c x θ) el) :
    bounded_rational_expression ((N + 1) ^ 2) (Sum.elim c x) v := by
  have h_aeval_eq_5 : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = eval_split_vars_hom c (x ∘ e) P := by
    intro P
    rw [aeval_rename, aeval_split_sum_elim, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom =
      eval_split_vars_hom c (x ∘ e) :=
    RingHom.ext fun P => by simpa using h_aeval_eq_5 P
  have total_coeff_degree := slope_eq_lambda.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine height_le_mono ?_ (sum_polynomial_norm_height_bounds _ _ fun i hi =>
      height_le_mono (?_ : N + i * N ≤ N + N * N)
          (valuation_mul_mem (height_rename_preserves (slope_eq_lambda.2 i) _) (height_bound_pow hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact height_le_mono (by nlinarith) (height_rename_preserves hdl _)
  · rw [h_aeval_eq_5]
    exact hD
  · rw [h_aeval_eq_5, boolean_component_weight]
    unfold poly_eval_via_split_hom
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_split_sum_elim]

end Model

end valuation_evaluation_growth

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results

namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.graded_valuation_witt_vectors bounded_height_framework.V.integral_over_ideal
  bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results.valuation_evaluation_growth
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst existence_of_specialized_valuation_extension)
open Fintype (card)

theorem main_theorem_number_field_approximation_and_witt_vectors_3 (lift_poly_with_tau_coefficients : algebraic_independence_extension_auxiliary_vanishing_and_main_results_3) (relation : degree_bound_property_auxiliary_vanishing_and_main_results)
    (model : parametrization_property_from_growth_auxiliary_vanishing_and_main_results_3) :
    full_hypothesis_chain_implies_specialized_valuation_dichotomy := by
  intro hlift h_generic hcover a G G' reduce_polynomial_identity_to_S hquot h_jacobian_val_bounds hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x
      hs hι h_rho_2 hρ
    het hx0 hnd
  obtain ⟨h_growth_axioms, h_sub_ne_zero⟩ := reduce_polynomial_identity_to_S
  obtain ⟨K, _, _, x', z, hloc, hF, hx, h_lifted_bound, hind⟩ := lift_poly_with_tau_coefficients hlift F γ ι s c e ρ x het
  have subst_commute := root_transfer_along_algebra_map _ c ρ x' h_lifted_bound
  obtain ⟨γ', _, c', j, θ, W, B, A, h_sym, hθ, hW, hB, hA, h_nat_degree_bound, h_prod_bound⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ subst_commute hind
  dsimp only at h_prod_bound
  obtain ⟨eval_nonzero, exists_orthogonal_nilpotent_element, h_orthogonal, hBA⟩ := h_prod_bound
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have h_comp_eq : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, eval_split_vars_hom (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (eval_split_vars_hom (algebraMap F K ∘ c) x' P) = eval_split_vars_hom c x P := by
    intro P
    have h := aeval_subst_commutes_with_valuation z hF c x' hxA P
    rwa [hvx] at h
  have h_aeval_eq_5 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      eval_split_vars_hom (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) =
          eval_split_vars_hom (algebraMap F K ∘ c) x' P := by
    intro P
    rw [rename_compat_valuation_evaluation_and_growth_bounds, Function.comp_assoc, h_sym.1]
  have kernel_nonzero : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, eval_split_vars_hom c x P ≠ 0 →
      eval_split_vars_hom (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [h_aeval_eq_5] at h0
    apply hP
    rw [← (hspec P).2, h0, val_zero_gray_code_binary_enumeration_2]
  have h_log_height_nonneg : ∀ l, x' l ≠ 0 := fun l h0 => hx0 l (by rw [← (hx l).2, h0, val_zero_gray_code_binary_enumeration_2])
  set g₁ := G g + a + g with hg₁
  have h_thousand_le := g_dominates_b_under h_growth_axioms g
  have h_iterate_bound_6 : g₁ ≤ G^[2] g := by
    have h := grow_cubic_lower_bound h_growth_axioms (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := h_sym.2.1
    omega
  obtain ⟨Φ, _, 𝓜, injective_power_product_identity, co, sym, model_condition, -, existence_special_eigenvector, h_eigenvector, huniv⟩ :=
      model h_generic hcover a G h_growth_axioms hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f))
        (fun f => rename (Sum.map j id) (den f)) hs hcard
    (height_le_mono (by omega) hθ) (poly_height_le_mono (by omega) hW) (poly_height_le_mono (by omega) hB)
    (fun l => poly_height_le_mono (by omega) (hA l)) h_nat_degree_bound hind h_log_height_nonneg
    (fun f => ⟨height_le_mono (by omega) (height_rename_preserves (hnd f).1 _),
      height_le_mono (by omega) (height_rename_preserves (hnd f).2.1 _), kernel_nonzero _ (hnd f).2.2.1,
          kernel_nonzero _ (hnd f).2.2.2⟩)
    eval_nonzero exists_orthogonal_nilpotent_element h_orthogonal hBA
  set N := G^[4] g₁ with hN
  have n_le_iterate : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact iterated_map_zero_monotone_iterate h_growth_axioms le_rfl h_iterate_bound_6
  have is_match_at : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi =>
      (iterated_map_zero_monotone_iterate h_growth_axioms hi le_rfl).trans (h_sub_ne_zero g)
  have g_le_n : G g ≤ N := by
    have h := iterated_map_zero_monotone_iterate h_growth_axioms (i := 1) (j := 4) (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have h_derivation_bounds : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact is_match_at 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => height_nonneg_valuation_evaluation_and_growth_bounds (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => h_sym.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h_sym.2.1) (by positivity)
  by_cases h_analytic_2 : eval_split_vars_hom c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply existence_special_eigenvector.1.ne_zero
      rw [← aeval_subst_composition, h0, map_zero]
    have h_homogeneous_in_set : aeval (x ∘ e) (subst c' 𝓜.dl) = 0 := by
      rw [aeval_subst_eq_F]
      exact h_analytic_2
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) model_condition.2.2.2.1 hsub h_homogeneous_in_set
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (growth_function_lower_bound_valuation_evaluation_growth h_growth_axioms (by omega) (g_le_n.trans n_le_iterate)).trans h_derivation_bounds
    refine number_field_bound_monotone hrel (n_le_iterate.trans (is_match_at 6 (by omega))) ?_
    have := real_inequality_growth (Y := 0) hS le_rfl hC hM
    simpa using this
  have h_g_le_g_prime_2 : G g ≤ G' g := by
    have h := is_match_at 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases h_exists_split : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, main_estimates_and_descent g h ∧ eval_split_vars_hom c x h = 0 ∧
      eval_split_vars_hom (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, height_bound_with_discriminant_height_and_lattice_definitions, hh'⟩ := h_exists_split
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, laurent_bound⟩ := h_jacobian_val_bounds g F K γ ι c (Finset.univ.map e) ρ h x'
        (by omega) hρ hh subst_commute
    rw [aeval_subst_composition c x' h] at laurent_bound
    have hrel := height_bound_from_vanishing_subst relation z hF e c P hP hP0 x' x hx (hspec h).1 hh'
      (by rw [(hspec h).2, height_bound_with_discriminant_height_and_lattice_definitions]) laurent_bound
    have h2 : G g + 1 ≤ G' g := le_trans
        (show G g + 1 ≤ G (G g) by have := g_dominates_b_under h_growth_axioms (G g); omega)
      (is_match_at 2 (by omega))
    refine number_field_bound_monotone hrel h_g_le_g_prime_2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
        (by positivity))
  · right
    push Not at h_exists_split
    obtain ⟨h_eval_in_a_3, h_eval_sum_in_a⟩ := aeval_subst_commutes_with_valuation z hF c' (x' ∘ e) (fun i => hxA _) 𝓜.dl
    rw [h_comp_eq] at h_eval_sum_in_a
    obtain ⟨h_embed_in_ring, h_eval_in_a⟩ := aeval_subst_commutes_with_valuation z hF c' x' hxA θ
    rw [hvx] at h_eval_in_a
    have injective_power_product : ∀ f, injective_power_product_identity f ∈ z.A ∧
        eval_split_vars_hom c' (x ∘ e) 𝓜.dl * z.val (injective_power_product_identity f) = poly_eval_via_split_hom c' (x ∘ e) (eval_split_vars_hom c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨h_eval_in_a_2, h_intro_33⟩ := iterated_eval_subst_commutes_with_valuation z hF c' (x' ∘ e) (fun i => hxA _) h_embed_in_ring (𝓜.el f)
      rw [h_comp_eq, h_eval_in_a] at h_intro_33
      have hinv : (eval_split_vars_hom (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ h_eval_in_a_3 (by rw [h_eval_sum_in_a]; exact h_analytic_2)
      have hmem : injective_power_product_identity f ∈ z.A := by
        have h := existence_special_eigenvector.2.2 f
        have hq : injective_power_product_identity f = (eval_split_vars_hom (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            poly_eval_via_split_hom (algebraMap F K ∘ c') (x' ∘ e) (eval_split_vars_hom (algebraMap F K ∘ c') x' θ)
                (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ existence_special_eigenvector.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv h_eval_in_a_2
      refine ⟨hmem, ?_⟩
      rw [← h_eval_sum_in_a, ← val_mul_degree_bound z h_eval_in_a_3 hmem, existence_special_eigenvector.2.2 f, h_intro_33]
    have hWx : poly_eval_via_split_hom c' (x ∘ e) (eval_split_vars_hom c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, h_poly_eval_in_a⟩ := iterated_eval_subst_commutes_with_valuation z hF c' (x' ∘ e) (fun i => hxA _) h_embed_in_ring 𝓜.W
      rw [h_comp_eq, h_eval_in_a, existence_special_eigenvector.2.1, val_zero_gray_code_binary_enumeration_2] at h_poly_eval_in_a
      exact h_poly_eval_in_a.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, eval_split_vars_hom c' x θ, fun f => z.val (injective_power_product_identity f),
        co, sym,
      ⟨h_sym.1, h_sym.2.1.trans h_g_le_g_prime_2, fun k => (h_sym.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h_g_le_g_prime_2) (by positivity))⟩,
      ideal_property_monotone (n_le_iterate.trans (is_match_at 6 (by omega))) model_condition,
          ⟨isUnit_iff_ne_zero.mpr h_analytic_2, hWx, fun f => (injective_power_product f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show injective_power_product_identity (co l) = x' l from congrFun h_eigenvector l, (hx l).2]
    · intro f
      have hq := algebraic_integer_height_bound_valuation_evaluation_and_growth_bounds c' x e θ (𝓜.el f) 𝓜.dl (height_le_mono g_le_n hθ)
          (model_condition.2.2.2.2.2.1 f)
        model_condition.2.2.2.1 h_analytic_2 (injective_power_product f).2
      have h_approx_bound_12 := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at h_approx_bound_12
      simp only [Sum.elim_inl, Sum.elim_inr] at h_approx_bound_12
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (grow_cubic_lower_bound h_growth_axioms N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := iterated_map_zero_monotone_iterate h_growth_axioms (i := 2) (j := 2) le_rfl n_le_iterate
        rw [← Function.iterate_add_apply] at h
        exact le_trans (h_growth_axioms.1 hsq) h
      have h_quadratic_form_lattice_bounds : G g ≤ G^[8] g := by
        have h := iterated_map_zero_monotone_iterate h_growth_axioms (i := 1) (j := 8) (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have filtered_filtration : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact h_sub_ne_zero g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (growth_function_lower_bound_valuation_evaluation_growth h_growth_axioms (by omega) h_quadratic_form_lattice_bounds).trans filtered_filtration
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun l _ => height_nonneg_valuation_evaluation_and_growth_bounds _
      rw [← add_assoc] at h_approx_bound_12
      exact h_approx_bound_12.trans (real_inequality_growth hS hX hC hM)
    · intro S _ c'' T Θ v' h_t_mem_invariant h_witt_cond
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' h_t_mem_invariant h_witt_cond
      refine ⟨h1, fun f => ?_, fun h hh height_bound_with_discriminant_height_and_lattice_definitions => ?_⟩
      · simpa only [rename_compat_valuation_evaluation_and_growth_bounds] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [h_aeval_eq_5]; exact h_exists_split h hh height_bound_with_discriminant_height_and_lattice_definitions)
        rwa [rename_compat_valuation_evaluation_and_growth_bounds] at h4

end bounded_height_framework.V.four_distinct_indices
