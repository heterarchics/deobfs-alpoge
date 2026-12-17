module
public import Proofs.bounded_height_transfer
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.graded_valuation_witt_vectors bounded_height_framework.V.integral_over_ideal
  bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst extension_field_existence)
open bounded_height_framework.V.height_bound_framework_2 (is_closed_under_inverse)
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)
open Fintype (card)

namespace valuation_evaluation_growth

section Point
variable {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F)

theorem val_equals_phi (y : z.A) : z.val y = z.φ y := by
  simp [pointed_stalk_hom.val]

theorem valuation_zero_is_zero_height_bound_algebraic_independence : z.val 0 = 0 := by
  simpa using val_equals_phi z 0

theorem valuation_val_mul {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  have h := val_equals_phi z (⟨y, hy⟩ * ⟨y', hy'⟩)
  rw [map_mul, ← val_equals_phi, ← val_equals_phi] at h
  exact h

variable [Algebra F K] (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)

def eval_sum_hom_to_A {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) : MvPolynomial (γ ⊕ σ) ℤ →+* z.A :=
  eval₂Hom (Int.castRingHom z.A) (Sum.elim (fun k => ⟨algebraMap F K (c k), (hF _).1⟩) fun i => ⟨u i, hu i⟩)

def eval_hom_to_A {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) : MvPolynomial σ F →+* z.A :=
  eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hF f).1) fun i => ⟨u i, hu i⟩

include hF

theorem subtype_comp_eval_sum_hom {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (eval_sum_hom_to_A z hF c u hu) = ring_hom_from_pq (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [eval_sum_hom_to_A, ring_hom_from_pq]
  · rintro (k | i) <;> simp [eval_sum_hom_to_A, ring_hom_from_pq]

theorem phi_comp_eval_sum_hom {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (eval_sum_hom_to_A z hF c u hu) = ring_hom_from_pq c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [eval_sum_hom_to_A, ring_hom_from_pq]
  · rintro (k | i)
    · simp only [eval_sum_hom_to_A, RingHom.comp_apply, ring_hom_from_pq, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← val_equals_phi]
      exact (hF _).2
    · simp only [eval_sum_hom_to_A, RingHom.comp_apply, ring_hom_from_pq, coe_eval₂Hom, eval₂_X, Sum.elim_inr, Function.comp_apply]
      rw [← val_equals_phi]

theorem subtype_comp_eval_hom {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (eval_hom_to_A z hF u hu) = (aeval u).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f; simp [eval_hom_to_A]
  · intro i; simp [eval_hom_to_A]

theorem phi_comp_eval_hom {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (eval_hom_to_A z hF u hu) = (aeval (z.val ∘ u)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f
    simp only [eval_hom_to_A, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← val_equals_phi]
    exact (hF f).2
  · intro i
    simp only [eval_hom_to_A, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_X, Function.comp_apply]
    rw [← val_equals_phi]

theorem eval_sum_hom_lands_in_A {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    ring_hom_from_pq (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (ring_hom_from_pq (algebraMap F K ∘ c) u P) = ring_hom_from_pq c (z.val ∘ u) P := by
  have e1 : ring_hom_from_pq (algebraMap F K ∘ c) u P = (eval_sum_hom_to_A z hF c u hu P : K) :=
    (RingHom.congr_fun (subtype_comp_eval_sum_hom z hF c u hu) P).symm
  refine ⟨e1 ▸ (eval_sum_hom_to_A z hF c u hu P).2, ?_⟩
  rw [e1, val_equals_phi, ← RingHom.comp_apply, phi_comp_eval_sum_hom z hF c u hu]

theorem poly_eval_lands_in_A {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K} (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    poly_eval_via_split_hom (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (poly_eval_via_split_hom (algebraMap F K ∘ c) u Θ q) = poly_eval_via_split_hom c (z.val ∘ u) (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (eval_sum_hom_to_A z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (ring_hom_from_pq (algebraMap F K ∘ c) u) Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← subtype_comp_eval_sum_hom z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (ring_hom_from_pq c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← phi_comp_eval_sum_hom z hF c u hu]
    · simp [ψ, val_equals_phi z ⟨Θ, hΘ⟩]
  have e1 : poly_eval_via_split_hom (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1 q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, val_equals_phi, ← RingHom.comp_apply, h2]
  rfl

theorem eval_val_preserves_roots {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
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
      simpa [ψ] using RingHom.congr_fun (phi_comp_eval_hom z hF u hu) p
    · simp [ψ, val_equals_phi z ⟨y, hy⟩]
  have e1 : R.eval₂ (aeval u).toRingHom y = (ψ R : K) := (RingHom.congr_fun h1 R).symm
  refine ⟨e1 ▸ (ψ R).2, ?_⟩
  rw [e1, val_equals_phi, ← RingHom.comp_apply, h2]
  rfl

end Point

section section_main_2
variable {γ σ F : Type} [Field F]

theorem evaluation_via_sum_elim_equals_aeval {S : Type} [CommRing S] (c : γ → S) (x : σ → S) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    ring_hom_from_pq c x P = aeval (Sum.elim c x) P := by
  rw [ring_hom_from_pq, aeval_def, algebraMap_int_eq]
  rfl

theorem rename_compat_valuation_evaluation_and_growth_bounds {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : ring_hom_from_pq c x (rename (Sum.map j id) P) = ring_hom_from_pq (c ∘ j) x P := by
  rw [evaluation_via_sum_elim_equals_aeval, evaluation_via_sum_elim_equals_aeval, aeval_rename, Sum.elim_comp_map]
  rfl

theorem subst_then_aeval_equals_custom_eval {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = ring_hom_from_pq (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [subst, ring_hom_from_pq]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [ring_hom_from_pq]

theorem aeval_subst_eq_F (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = ring_hom_from_pq c u P :=
  subst_then_aeval_equals_custom_eval c u P

theorem subst_map_algebra_map_commute {K : Type} [Field K] [Algebra F K] (c : γ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K) (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp

theorem subst_commute_algebra_map {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι) (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x) : jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => subst c (ρ i)) x := by
  simpa only [jacobian_nondegeneracy_algebraic_independence_bounding, subst_map_algebra_map_commute, pderiv_map, MvPolynomial.aeval_map_algebraMap] using h

end section_main_2

section section_scope
variable {γ ι F : Type} [Field F] {s : ℕ} (e : Fin s ↪ ι)

def index (t : Finset.univ.map e) : Fin s := (Finset.mem_map.1 t.2).choose

theorem index_left_inverse (t : Finset.univ.map e) : e (index e t) = t := (Finset.mem_map.1 t.2).choose_spec.2

def reindex_kappa_iota_psi : γ ⊕ Option (Finset.univ.map e) → Option (γ ⊕ Fin s) :=
  Sum.elim (fun k => some (.inl k)) fun o => o.elim none fun t => some (.inr (index e t))

def eval_gamma_coeffs {σ : Type} (c : γ → F) : MvPolynomial (γ ⊕ σ) ℤ →+* MvPolynomial σ F :=
  (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom

def convert_to_univariate (c : γ → F) (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) :
    Polynomial (MvPolynomial (Fin s) F) :=
  (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (reindex_kappa_iota_psi e) P)).map (eval_gamma_coeffs c)

theorem eval_convert_to_univariate {L : Type} [CommRing L] [Algebra F L] (c : γ → F)
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (y : L) (w : Fin s → L) :
    aeval (fun o => o.elim y fun t => w (index e t)) (subst c P) = (convert_to_univariate e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, convert_to_univariate, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [subst, map_add, Polynomial.map_add, Polynomial.eval₂_add, convert_to_univariate] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, convert_to_univariate] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [reindex_kappa_iota_psi, eval_gamma_coeffs, optionEquivLeft_X_some]
    · simp [reindex_kappa_iota_psi, eval_gamma_coeffs, optionEquivLeft_X_none]
    · simp [reindex_kappa_iota_psi, eval_gamma_coeffs, optionEquivLeft_X_some]

end section_scope

section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}

theorem monotone_number_field_degree_bound {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : height_bound_exists_diophantine_approximation_framework_2 d r t) (hd : d ≤ d')
    (hr : r ≤ r') : height_bound_exists_diophantine_approximation_framework_2 d' r' t :=
  let ⟨H, h0, total_coeff_degree, hc, boolean_component_weight⟩ := h
  ⟨H, h0, total_coeff_degree.trans hd, fun α => (hc α).trans hr, boolean_component_weight⟩

theorem height_bound_from_vanishing_valuation_evaluation_and_growth_bounds (relation : nonvanishing_polynomial_degree_bound) (z : pointed_stalk_hom K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι) (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : main_estimates_and_descent g P) (hP0 : subst c P ≠ 0) (x' : ι → K)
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
    rw [hPf, ← eval_convert_to_univariate, hw]
    exact hrel
  have kernel_nonzero : approximation_transfer_3 ≠ 0 := by
    intro h0
    apply hP0
    have h1 := eval_convert_to_univariate e c P (L := MvPolynomial (Option (Finset.univ.map e)) F) (X none)
      (fun i => X (some ⟨e i, Finset.mem_map_of_mem e (Finset.mem_univ i)⟩))
    have hX : (fun o : Option (Finset.univ.map e) => o.elim (X none) fun t =>
        (X (some ⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩) :
          MvPolynomial (Option (Finset.univ.map e)) F)) = X := by
      funext o
      cases o with
      | none => rfl
      | some t =>
        have ht : (⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩ : Finset.univ.map e) = t :=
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
  obtain ⟨-, complex_sign_to_zmod2⟩ := eval_val_preserves_roots z hF (x' ∘ e) (fun i => (hx _).1) hy R
  have hxe : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  rw [eval_zero_3, valuation_zero_is_zero_height_bound_algebraic_independence, hxe, hyv, Polynomial.eval₂_at_zero, r_nonneg] at complex_sign_to_zmod2
  set q := (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (reindex_kappa_iota_psi e) P)).coeff k
  have hq : approximation_transfer_3.coeff k = subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((gheight_optionEquivLeft (degree_bound_rename_injective hP _)).2 k) ?_ ?_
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

theorem grow_function_dominates_power (hG : dominates_tower a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by norm_num) _) (grow_cubic_lower_bound hG b)

theorem iterate_growth_lower_bound_field_lifting_and_implicit_function (hG : dominates_tower a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((grow_function_dominates_power hG _).trans' (by omega))

theorem iterate_monotone_field_jacobian_criterion_main (hG : dominates_tower a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  refine (Monotone.iterate hG.1 i hb).trans ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact Monotone.iterate hG.1 i (iterate_growth_lower_bound_field_lifting_and_implicit_function hG d b')

theorem quadratic_bound_by_growth (hG : dominates_tower a G) {A B M : ℕ} (hA : A ≤ M + 1) (hB : B ≤ M) : A * (1 + B * B) ≤ G M := by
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

theorem property_monotone_in_degree_mv_poly_degree_monotonicity {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : bounded_univariate_poly_of_mv g q) : bounded_univariate_poly_of_mv g' q :=
  ⟨hq.1.trans h, fun k => integrality_degree_monotone_polynomial_homogenization_lift h (hq.2 k)⟩

theorem degree_monotonicity_jacobian_nonzero_bounds {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (boolean_component_weight : is_basis_x g 𝓜 I) : is_basis_x g' 𝓜 I :=
  ⟨boolean_component_weight.1, boolean_component_weight.2.1, boolean_component_weight.2.2.1.trans h, integrality_degree_monotone_polynomial_homogenization_lift h boolean_component_weight.2.2.2.1, property_monotone_in_degree_mv_poly_degree_monotonicity h boolean_component_weight.2.2.2.2.1,
    fun f => property_monotone_in_degree_mv_poly_degree_monotonicity h (boolean_component_weight.2.2.2.2.2.1 f), fun β => integrality_degree_monotone_polynomial_homogenization_lift h (boolean_component_weight.2.2.2.2.2.2 β)⟩

theorem height_nonneg_valuation_evaluation_and_growth_bounds [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem schmidt_subspace_main_lemma {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : main_estimates_and_descent N θ) (slope_eq_lambda : bounded_univariate_poly_of_mv N el) (hdl : main_estimates_and_descent N dl) {v : F} (hD : ring_hom_from_pq c (x ∘ e) dl ≠ 0)
    (boolean_component_weight : ring_hom_from_pq c (x ∘ e) dl * v = poly_eval_via_split_hom c (x ∘ e) (ring_hom_from_pq c x θ) el) :
    bounded_rational_expression ((N + 1) ^ 2) (Sum.elim c x) v := by
  have h_aeval_eq_8 : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = ring_hom_from_pq c (x ∘ e) P := by
    intro P
    rw [aeval_rename, evaluation_via_sum_elim_equals_aeval, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom = ring_hom_from_pq c (x ∘ e) :=
    RingHom.ext fun P => by simpa using h_aeval_eq_8 P
  have total_coeff_degree := slope_eq_lambda.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine integrality_degree_monotone_polynomial_homogenization_lift ?_ (vgt_sum_finite _ _ fun i hi =>
      integrality_degree_monotone_polynomial_homogenization_lift (?_ : N + i * N ≤ N + N * N) (product_degree_bound_homogenization_degree_bounds_2 (degree_bound_rename_injective (slope_eq_lambda.2 i) _) (pow_bounded_complexity_framework hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact integrality_degree_monotone_polynomial_homogenization_lift (by nlinarith) (degree_bound_rename_injective hdl _)
  · rw [h_aeval_eq_8]
    exact hD
  · rw [h_aeval_eq_8, boolean_component_weight]
    unfold poly_eval_via_split_hom
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← evaluation_via_sum_elim_equals_aeval]

end Model

end valuation_evaluation_growth

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results

namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.graded_valuation_witt_vectors bounded_height_framework.V.integral_over_ideal bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height
  bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results.valuation_evaluation_growth
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst extension_field_existence)
open Fintype (card)

theorem main_theorem_composite_number_field_approximation_and_witt_vectors (lifted_polynomial : algebraic_independence_extension_auxiliary_vanishing_and_main_results_2) (relation : nonvanishing_polynomial_degree_bound) (model : main_conjecture_statement_auxiliary_vanishing_and_main_results) :
    inductive_step_for_symmetry := by
  intro hlift h_generic hcover a G G' reduce_polynomial_identity_to_S hquot h_jacobian_val_bounds hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x hs hι h_rho_2 hρ
    het hx0 hnd
  obtain ⟨h_growth_axioms, h_sub_ne_zero⟩ := reduce_polynomial_identity_to_S
  obtain ⟨K, _, _, x', z, hloc, hF, hx, h_lifted_bound, hind⟩ := lifted_polynomial hlift F γ ι s c e ρ x het
  have subst_commute := subst_commute_algebra_map _ c ρ x' h_lifted_bound
  obtain ⟨γ', _, c', j, θ, W, B, A, h_sym, hθ, hW, hB, hA, h_nat_degree_bound_2, h_prod_bound⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ subst_commute hind
  dsimp only at h_prod_bound
  obtain ⟨eval_nonzero_2, exists_orthogonal_nilpotent_element, h_orthogonal_2, hBA⟩ := h_prod_bound
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have h_comp_eq_3 : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, ring_hom_from_pq (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (ring_hom_from_pq (algebraMap F K ∘ c) x' P) = ring_hom_from_pq c x P := by
    intro P
    have h := eval_sum_hom_lands_in_A z hF c x' hxA P
    rwa [hvx] at h
  have h_aeval_eq_8 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      ring_hom_from_pq (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) = ring_hom_from_pq (algebraMap F K ∘ c) x' P := by
    intro P
    rw [rename_compat_valuation_evaluation_and_growth_bounds, Function.comp_assoc, h_sym.1]
  have kernel_nonzero : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, ring_hom_from_pq c x P ≠ 0 →
      ring_hom_from_pq (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [h_aeval_eq_8] at h0
    apply hP
    rw [← (hspec P).2, h0, valuation_zero_is_zero_height_bound_algebraic_independence]
  have h_log_height_nonneg : ∀ l, x' l ≠ 0 := fun l h0 => hx0 l (by rw [← (hx l).2, h0, valuation_zero_is_zero_height_bound_algebraic_independence])
  set g₁ := G g + a + g with hg₁
  have h_thousand_le := grow_function_dominates_power h_growth_axioms g
  have h_iterate_bound_9 : g₁ ≤ G^[2] g := by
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
  obtain ⟨Φ, _, 𝓜, injective_power_product_identity, co, sym, model_condition_2, -, existence_special_eigenvector, h_eigenvector, huniv⟩ := model h_generic hcover a G h_growth_axioms hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f)) (fun f => rename (Sum.map j id) (den f)) hs hcard
    (integrality_degree_monotone_polynomial_homogenization_lift (by omega) hθ) (property_monotone_in_degree_mv_poly_degree_monotonicity (by omega) hW) (property_monotone_in_degree_mv_poly_degree_monotonicity (by omega) hB)
    (fun l => property_monotone_in_degree_mv_poly_degree_monotonicity (by omega) (hA l)) h_nat_degree_bound_2 hind h_log_height_nonneg
    (fun f => ⟨integrality_degree_monotone_polynomial_homogenization_lift (by omega) (degree_bound_rename_injective (hnd f).1 _),
      integrality_degree_monotone_polynomial_homogenization_lift (by omega) (degree_bound_rename_injective (hnd f).2.1 _), kernel_nonzero _ (hnd f).2.2.1, kernel_nonzero _ (hnd f).2.2.2⟩)
    eval_nonzero_2 exists_orthogonal_nilpotent_element h_orthogonal_2 hBA
  set N := G^[4] g₁ with hN
  have n_le_iterate : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact iterate_monotone_field_jacobian_criterion_main h_growth_axioms le_rfl h_iterate_bound_9
  have is_match_at : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi => (iterate_monotone_field_jacobian_criterion_main h_growth_axioms hi le_rfl).trans (h_sub_ne_zero g)
  have g_le_n : G g ≤ N := by
    have h := iterate_monotone_field_jacobian_criterion_main h_growth_axioms (i := 1) (j := 4) (by norm_num) (show g ≤ g₁ by omega)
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
  by_cases h_analytic_2 : ring_hom_from_pq c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply existence_special_eigenvector.1.ne_zero
      rw [← subst_then_aeval_equals_custom_eval, h0, map_zero]
    have h_homogeneous_in_set : aeval (x ∘ e) (subst c' 𝓜.dl) = 0 := by
      rw [aeval_subst_eq_F]
      exact h_analytic_2
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) model_condition_2.2.2.2.1 hsub h_homogeneous_in_set
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (quadratic_bound_by_growth h_growth_axioms (by omega) (g_le_n.trans n_le_iterate)).trans h_derivation_bounds
    refine monotone_number_field_degree_bound hrel (n_le_iterate.trans (is_match_at 6 (by omega))) ?_
    have := real_inequality_growth (Y := 0) hS le_rfl hC hM
    simpa using this
  have h_g_le_g_prime_2 : G g ≤ G' g := by
    have h := is_match_at 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases h_exists_split : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, main_estimates_and_descent g h ∧ ring_hom_from_pq c x h = 0 ∧
      ring_hom_from_pq (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, height_bound_with_discriminant_height_and_lattice_definitions, hh'⟩ := h_exists_split
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, laurent_bound⟩ := h_jacobian_val_bounds g F K γ ι c (Finset.univ.map e) ρ h x' (by omega) hρ hh subst_commute
    rw [subst_then_aeval_equals_custom_eval c x' h] at laurent_bound
    have hrel := height_bound_from_vanishing_valuation_evaluation_and_growth_bounds relation z hF e c P hP hP0 x' x hx (hspec h).1 hh'
      (by rw [(hspec h).2, height_bound_with_discriminant_height_and_lattice_definitions]) laurent_bound
    have h2 : G g + 1 ≤ G' g := le_trans (show G g + 1 ≤ G (G g) by have := grow_function_dominates_power h_growth_axioms (G g); omega)
      (is_match_at 2 (by omega))
    refine monotone_number_field_degree_bound hrel h_g_le_g_prime_2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (by positivity))
  · right
    push Not at h_exists_split
    obtain ⟨h_eval_in_a_3, h_eval_sum_in_a⟩ := eval_sum_hom_lands_in_A z hF c' (x' ∘ e) (fun i => hxA _) 𝓜.dl
    rw [h_comp_eq_3] at h_eval_sum_in_a
    obtain ⟨h_embed_in_ring, h_eval_in_a⟩ := eval_sum_hom_lands_in_A z hF c' x' hxA θ
    rw [hvx] at h_eval_in_a
    have injective_power_product : ∀ f, injective_power_product_identity f ∈ z.A ∧
        ring_hom_from_pq c' (x ∘ e) 𝓜.dl * z.val (injective_power_product_identity f) = poly_eval_via_split_hom c' (x ∘ e) (ring_hom_from_pq c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨h_eval_in_a_2, h_intro_56⟩ := poly_eval_lands_in_A z hF c' (x' ∘ e) (fun i => hxA _) h_embed_in_ring (𝓜.el f)
      rw [h_comp_eq_3, h_eval_in_a] at h_intro_56
      have hinv : (ring_hom_from_pq (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ h_eval_in_a_3 (by rw [h_eval_sum_in_a]; exact h_analytic_2)
      have hmem : injective_power_product_identity f ∈ z.A := by
        have h := existence_special_eigenvector.2.2 f
        have hq : injective_power_product_identity f = (ring_hom_from_pq (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            poly_eval_via_split_hom (algebraMap F K ∘ c') (x' ∘ e) (ring_hom_from_pq (algebraMap F K ∘ c') x' θ) (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ existence_special_eigenvector.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv h_eval_in_a_2
      refine ⟨hmem, ?_⟩
      rw [← h_eval_sum_in_a, ← valuation_val_mul z h_eval_in_a_3 hmem, existence_special_eigenvector.2.2 f, h_intro_56]
    have hWx : poly_eval_via_split_hom c' (x ∘ e) (ring_hom_from_pq c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, h_poly_eval_in_a⟩ := poly_eval_lands_in_A z hF c' (x' ∘ e) (fun i => hxA _) h_embed_in_ring 𝓜.W
      rw [h_comp_eq_3, h_eval_in_a, existence_special_eigenvector.2.1, valuation_zero_is_zero_height_bound_algebraic_independence] at h_poly_eval_in_a
      exact h_poly_eval_in_a.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, ring_hom_from_pq c' x θ, fun f => z.val (injective_power_product_identity f), co, sym,
      ⟨h_sym.1, h_sym.2.1.trans h_g_le_g_prime_2, fun k => (h_sym.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h_g_le_g_prime_2) (by positivity))⟩,
      degree_monotonicity_jacobian_nonzero_bounds (n_le_iterate.trans (is_match_at 6 (by omega))) model_condition_2, ⟨isUnit_iff_ne_zero.mpr h_analytic_2, hWx, fun f => (injective_power_product f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show injective_power_product_identity (co l) = x' l from congrFun h_eigenvector l, (hx l).2]
    · intro f
      have hq := schmidt_subspace_main_lemma c' x e θ (𝓜.el f) 𝓜.dl (integrality_degree_monotone_polynomial_homogenization_lift g_le_n hθ) (model_condition_2.2.2.2.2.2.1 f)
        model_condition_2.2.2.2.1 h_analytic_2 (injective_power_product f).2
      have h_approx_bound_12 := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at h_approx_bound_12
      simp only [Sum.elim_inl, Sum.elim_inr] at h_approx_bound_12
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (grow_cubic_lower_bound h_growth_axioms N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := iterate_monotone_field_jacobian_criterion_main h_growth_axioms (i := 2) (j := 2) le_rfl n_le_iterate
        rw [← Function.iterate_add_apply] at h
        exact le_trans (h_growth_axioms.1 hsq) h
      have h_quadratic_form_lattice_bounds : G g ≤ G^[8] g := by
        have h := iterate_monotone_field_jacobian_criterion_main h_growth_axioms (i := 1) (j := 8) (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have filtered_filtration : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact h_sub_ne_zero g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (quadratic_bound_by_growth h_growth_axioms (by omega) h_quadratic_form_lattice_bounds).trans filtered_filtration
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun l _ => height_nonneg_valuation_evaluation_and_growth_bounds _
      rw [← add_assoc] at h_approx_bound_12
      exact h_approx_bound_12.trans (real_inequality_growth hS hX hC hM)
    · intro S _ c'' T Θ v' h_t_mem_invariant h_witt_cond
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' h_t_mem_invariant h_witt_cond
      refine ⟨h1, fun f => ?_, fun h hh height_bound_with_discriminant_height_and_lattice_definitions => ?_⟩
      · simpa only [rename_compat_valuation_evaluation_and_growth_bounds] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [h_aeval_eq_8]; exact h_exists_split h hh height_bound_with_discriminant_height_and_lattice_definitions)
        rwa [rename_compat_valuation_evaluation_and_growth_bounds] at h4

end bounded_height_framework.V.four_distinct_indices
