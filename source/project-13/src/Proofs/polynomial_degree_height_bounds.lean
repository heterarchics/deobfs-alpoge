import Proofs.linear_system_lifting_chain

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.auxiliary_structure_system_frame
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.One
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
variable {F : Type} [Field F]

namespace degree_height_transfer

theorem height_le_mono (hB : polynomial_l1_norm_height) {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P := (hB ι ι g g' P P).1 h hP

theorem height_variable_polynomial_height_bounds_3 (hB : polynomial_l1_norm_height) {ι : Type} (i : ι) : main_estimates_and_descent 1 (X i : MvPolynomial ι ℤ) :=
  (hB ι ι 0 0 0 0).2.2.1 i

theorem of_zero_x (hB : polynomial_l1_norm_height) {ι : Type} (g : ℕ) : main_estimates_and_descent g (0 : MvPolynomial ι ℤ) :=
  (hB ι ι g g 0 0).2.1

theorem degree_one_is_any (hB : polynomial_l1_norm_height) {ι : Type} (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial ι ℤ) := by
  simpa using (hB ι ι g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem height_bound_neg (hB : polynomial_l1_norm_height) {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g (-P) := (hB ι ι g g P P).2.2.2.2.1 hP

theorem grade_additivity_sum (hB : polynomial_l1_norm_height) {ι : Type} {g : ℕ} {P Q : MvPolynomial ι ℤ}
    (hP : main_estimates_and_descent g P)
    (hQ : main_estimates_and_descent g Q) : main_estimates_and_descent (g + 1) (P + Q) := (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem degree_pderiv (hB : polynomial_l1_norm_height) {ι : Type} [DecidableEq ι] {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : main_estimates_and_descent g P) (i : ι) : main_estimates_and_descent (2 * g) (pderiv i P) := by
  convert (hB ι ι g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem height_rename_preserves (hB : polynomial_l1_norm_height) {ι τ : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (f : ι → τ)
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g (rename f P) := (hB ι τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem gheight_matrix_det (hB : polynomial_l1_norm_height) {ι τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial ι ℤ)) (h : ∀ i j, main_estimates_and_descent g (M i j)) :
    main_estimates_and_descent (card τ * (g + card τ)) M.det := (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem coeff_preserves_height_bound (hB : polynomial_l1_norm_height) {ι τ : Type} {g : ℕ} (R : MvPolynomial (ι ⊕ τ) ℤ)
    (hR : main_estimates_and_descent g R)
    (a : ι →₀ ℕ) : main_estimates_and_descent g ((sumAlgEquiv ℤ ι τ R).coeff a) :=
        (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR a

theorem degree_lower_bounds {N g W D l' : ℕ} : g ≤ combined_degree_bound_height_bound_main_4 N g W D l' := by
  unfold combined_degree_bound_height_bound_main_4 aux_bound_ng
  have : g ≤ (N + 1) * (2 * g + N + 2) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  omega

theorem lower_bound_on_combined_degree_bound {N g W D l' a : ℕ} (ha : a ≤ N) : a * (2 * g + a) + 2 ≤
    combined_degree_bound_height_bound_main_4 N g W D l' := by
  unfold combined_degree_bound_height_bound_main_4 aux_bound_ng
  have : a * (2 * g + a) ≤ (N + 1) * (2 * g + N + 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem aeval_split_sum_elim {γ ι S : Type} [CommRing S] (c : γ → S) (y : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_split_vars_hom c y P = aeval (Sum.elim c y) P := by
  simp [eval_split_vars_hom, aeval_def, algebraMap_int_eq]

theorem rename_aeval_commutes {γ ι Ξ S : Type} [CommRing S] (pt : ι → Ξ) (a : γ → S) (b : Ξ → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim a b) (rename (Sum.map id pt) P) =
        eval_split_vars_hom a (b ∘ pt) P := by
  have h : Sum.elim a b ∘ Sum.map id pt = Sum.elim a (b ∘ pt) := by
    funext k
    cases k <;> rfl
  rw [aeval_rename, aeval_split_sum_elim, h]

theorem transfer {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : polynomial_l1_norm_height) {G : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : algebraic_specialization_preservation G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : main_estimates_and_descent G P) (h0 : eval_split_vars_hom c₀ (q ∘ pt) P = 0) :
    eval_split_vars_hom c (v ∘ pt) P = 0 := by
  rw [← rename_aeval_commutes]
  exact hI _ (height_rename_preserves hB _ hP) (by rw [rename_aeval_commutes]; exact h0)

theorem transfer_evaluation_value {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : polynomial_l1_norm_height) {G B : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : algebraic_specialization_preservation G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : main_estimates_and_descent B P) (h_bound_ge : B + 2 ≤ G) (p : Ξ)
    (hp : q p = eval_split_vars_hom c₀ (q ∘ pt) P) : eval_split_vars_hom c (v ∘ pt) P = v p := by
  have hb : main_estimates_and_descent (B + 1) (rename (Sum.map id pt) P) :=
    height_rename_preserves hB _ (height_le_mono hB (by omega) hP)
  have hX : main_estimates_and_descent (B + 1) (-X (Sum.inr p) : MvPolynomial (γ ⊕ Ξ) ℤ) :=
    height_bound_neg hB (height_le_mono hB (by omega) (height_variable_polynomial_height_bounds_3 hB _))
  have h := hI _ (height_le_mono hB h_bound_ge (grade_additivity_sum hB hb hX)) (by
    rw [map_add, map_neg, rename_aeval_commutes, aeval_X, Sum.elim_inr, ← hp, add_neg_cancel])
  rw [map_add, map_neg, rename_aeval_commutes, aeval_X, Sum.elim_inr, add_neg_eq_zero] at h
  exact h

theorem subst_eq_map_aeval_split {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) :
    subst c P = map (aeval c).toRingHom (sumAlgEquiv ℤ τ γ (rename Sum.swap P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem coeff_subst_eq_aeval_coeff {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ)
    (m : τ →₀ ℕ) :
    (subst c P).coeff m = aeval c ((sumAlgEquiv ℤ τ γ (rename Sum.swap P)).coeff m) := by
  rw [subst_eq_map_aeval_split, coeff_map]
  rfl

theorem eval_subst_eq_mvpoly_eval {γ τ S : Type} [CommRing S] (c : γ → S) (y : τ → S)
    (P : MvPolynomial (γ ⊕ τ) ℤ) :
    eval y (subst c P) = eval_split_vars_hom c y P := by
  rw [aeval_split_sum_elim]
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp

theorem pderiv_subst_commute_jacobian_degree_bounds {γ τ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq τ] (c : γ → S) (j : τ)
    (P : MvPolynomial (γ ⊕ τ) ℤ) : pderiv j (subst c P) = subst c (pderiv (Sum.inr j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul, pderiv_mul, map_add] at *
    rw [hp]
    rcases k with a | b
    · simp [pderiv_X]
    · by_cases hb : b = j
      · subst hb; simp [pderiv_X]
      · simp [pderiv_X, hb]

theorem eval_substituted_jacobian_det_eq_split_hom {γ σ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq σ] {r : ℕ}
    (c : γ → S)
    (ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ) (y : σ ⊕ Fin r → S) :
    eval y (jacobian_matrix_outside_set fun i => subst c (ρ i)) =
      eval_split_vars_hom c y (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
  have h : (jacobian_matrix_outside_set fun i => subst c (ρ i)) =
      subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
    rw [jacobian_matrix_outside_set, show subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det =
      (aeval (Sum.elim (fun k => C (c k)) X) :
          MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ →ₐ[ℤ] MvPolynomial (σ ⊕ Fin r) S).toRingHom
        (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det from rfl, RingHom.map_det]
    congr 1
    funext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact pderiv_subst_commute_jacobian_degree_bounds c (Sum.inr j) (ρ i)
  rw [h, eval_subst_eq_mvpoly_eval]

theorem det_subst_commutes_with_eval {γ σ S : Type} [CommRing S] [Fintype σ] [DecidableEq σ] [DecidableEq γ]
    (E : Finset σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (c : γ → S) (y : σ → S) :
    eval_split_vars_hom c y (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else pderiv (Sum.inr j)
        (R i)).det =
      (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else eval_split_vars_hom c y
          (pderiv (Sum.inr j) (R i))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem name_x_has_preimage {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' δ g W D l' : ℕ}
    {𝓛 : system_data σ r} {c₀ : 𝓛.γ → F}
    {𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F} {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F}
    {nm : Ξ → Φ}
    (h : lifting_data_structure_implication_chain_lifting 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm) (l : σ ⊕ Fin r) : ∃ p, 𝒩.name.x l =
        some (nm p) := by
  have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg matrix_data_bundle.x h.names) l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hl
    exact absurd hl.symm (h.point.ne_zero l)
  | some φ =>
    obtain ⟨p, rfl⟩ := h.named (.inl l) φ hn
    exact ⟨p, rfl⟩

end degree_height_transfer

open degree_height_transfer in
theorem main_theorem_5 : degree_height_transfer := by
  intro hB σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c T v h hI boolean_component_weight hT z
  classical
  choose pt existence_special_eigenvector using name_x_has_preimage h
  have hx : x = (q ∘ nm) ∘ pt := funext fun l => by
    have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg matrix_data_bundle.x h.names) l
    rw [existence_special_eigenvector l] at hl
    exact hl.symm
  have hz : z.x = (v ∘ nm) ∘ pt := funext fun l => by
    show (𝒩.name.x l).elim 0 v = _
    rw [existence_special_eigenvector l]
    rfl
  have hG : g ≤ combined_degree_bound_height_bound_main_4 (card σ + r) g W D l' := degree_lower_bounds
  refine ⟨fun l => ?_, hT, fun i => ⟨?_, ?_⟩, ?_, fun i hi => ?_, ?_⟩
  · rw [hz]
    exact boolean_component_weight _
  · rw [hz]
    exact transfer hB hI pt _ (height_le_mono hB hG (h.size.2.2 i))
        (by rw [← hx]; exact h.point.zero i)
  · apply Finset.sup_le
    intro m hm
    by_contra hlt
    have e₀ := coeff_subst_eq_aeval_coeff c₀ (𝓛.ρ i) m
    have e₁ := coeff_subst_eq_aeval_coeff c (𝓛.ρ i) m
    have h0 : aeval c₀ ((sumAlgEquiv ℤ (σ ⊕ Fin r) 𝓛.γ (rename Sum.swap (𝓛.ρ i))).coeff m) = 0 := by
      rw [← e₀]
      by_contra kernel_nonzero
      exact hlt (le_trans (le_totalDegree (mem_support_iff.2 kernel_nonzero)) (h.degree i))
    have hQ := coeff_preserves_height_bound hB _ (height_rename_preserves hB Sum.swap (h.size.2.2 i)) m
    have h1 := hI (rename Sum.inl _) (height_le_mono hB hG (height_rename_preserves hB Sum.inl hQ))
      (by rw [aeval_rename, Sum.elim_comp_inl]; exact h0)
    rw [aeval_rename, Sum.elim_comp_inl, ← e₁] at h1
    exact mem_support_iff.1 hm h1
  · obtain ⟨p, hp⟩ := h.jacobian
    have left_kernel_of_one_minus_eps := gheight_matrix_det hB (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))
      (fun i _ => degree_pderiv hB (h.size.2.2 i) _)
    rw [Fintype.card_fin] at left_kernel_of_one_minus_eps
    rw [eval_substituted_jacobian_det_eq_split_hom, hz, transfer_evaluation_value hB hI pt _ left_kernel_of_one_minus_eps (lower_bound_on_combined_degree_bound (by omega)) p
      (by rw [← hx, ← eval_substituted_jacobian_det_eq_split_hom, ← coe_aeval_eq_eval]; exact hp)]
    exact boolean_component_weight _
  · have h0 : eval (x ∘ Sum.inl) (subst c₀ (𝓛.R i)) = 0 := by
      have h0 := h.point.etale.1 i hi
      rw [aeval_def, Algebra.algebraMap_self] at h0
      exact h0
    rw [eval_subst_eq_mvpoly_eval, hx] at h0
    rw [hz]
    exact transfer hB hI (pt ∘ Sum.inl) _ (height_le_mono hB hG (h.size.2.1 i)) h0
  · obtain ⟨p, hp⟩ := h.etale
    have hE := gheight_matrix_det hB (g := 2 * g) (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then
        (if i = j then (1 : MvPolynomial (𝓛.γ ⊕ σ) ℤ) else 0) else pderiv (Sum.inr j) (𝓛.R i))
      (fun i j => by
        simp only [Matrix.of_apply]
        split_ifs
        · exact degree_one_is_any hB _
        · exact of_zero_x hB _
        · exact degree_pderiv hB (h.size.2.1 i) _)
    rw [hx] at hp
    have e := transfer_evaluation_value hB hI (pt ∘ Sum.inl) _ hE (lower_bound_on_combined_degree_bound (by omega)) p
      (by rw [det_subst_commutes_with_eval]; exact hp)
    rw [hz, ← det_subst_commutes_with_eval]
    exact (congrArg IsUnit e).mpr (boolean_component_weight (nm p))

end bounded_height_framework.field_jacobian_criterion_main.auxiliary_structure_system_frame

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.auxiliary_structure_system_frame
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.One
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
variable {F : Type} [Field F]

namespace jacobian_degree_bound

theorem aeval_split_sum_elim {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_split_vars_hom c x P = aeval (Sum.elim c x) P := by
  rw [eval_split_vars_hom, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aeval_subst_composition {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem pderiv_subst_commute_jacobian_degree_bounds {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem aeval_pderiv_R {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l) q) := by
  rw [pderiv_subst_commute_jacobian_degree_bounds, aeval_subst_composition]

theorem bounded_degree_monotone_jacobian_degree_bounds (hB : polynomial_l1_norm_height) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → F} {y : F}
    (hy : bounded_rational_expression g w y) : bounded_rational_expression g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩

theorem of_zero_x (hB : polynomial_l1_norm_height) {τ : Type} (g : ℕ) : main_estimates_and_descent g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

theorem degree_pderiv (hB : polynomial_l1_norm_height) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : main_estimates_and_descent g P) (i : τ) :
    main_estimates_and_descent (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i

theorem height_rename_preserves (hB : polynomial_l1_norm_height) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : main_estimates_and_descent g P)
    (f : τ → τ') : main_estimates_and_descent g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f

theorem degree_bound_ite_constant (hB : polynomial_l1_norm_height) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    main_estimates_and_descent g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact of_zero_x hB g

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : system_data σ r) {c₀ : 𝓛.γ → F}

def jacobian_matrix_def_jacobian_degree_height : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0)
      (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def sigma_indicator_vector (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

def modified_jacobian_matrix : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def constraint_indicator_vector (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0

theorem jacobian_nondegenerate_implies_zero {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    (h_extra_6 : etale_point_data 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim c₀ x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => aeval (Sum.elim c₀ x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with left_kernel_of_one_minus_eps
  have det_bound_divisibility : J.det ≠ 0 := by
    have h := h_extra_6.h_det_ne_zero_3
    rw [jacobian_matrix_outside_set, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [left_kernel_of_one_minus_eps, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom]
    rw [aeval_pderiv_R]
  have boolean_component_weight : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := htan i
    rw [Fintype.sum_sum_type] at h
    simpa [hσ, left_kernel_of_one_minus_eps, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero det_bound_divisibility boolean_component_weight
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

variable {𝓛} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}

omit [Fintype σ] in
theorem jacobian_entry_degree_bound (hB : polynomial_l1_norm_height) {g : ℕ} (hS : 𝓛.size_parameter_class g) (a l : σ ⊕ Fin r) :
    main_estimates_and_descent (2 * g) (jacobian_matrix_def_jacobian_degree_height 𝓛 a l) := by
  rcases a with j | i
  · simp only [jacobian_matrix_def_jacobian_degree_height, Matrix.of_apply, Sum.elim_inl]
    exact degree_bound_ite_constant hB _ _
  · exact degree_pderiv hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem height_doubles (hB : polynomial_l1_norm_height) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    main_estimates_and_descent (2 * g) (sigma_indicator_vector 𝓛 i a) := by
  rcases a with j | i'
  · exact degree_bound_ite_constant hB _ _
  · exact of_zero_x hB _

omit [Fintype σ] in
theorem of_jacobian_degree_bound_3 (hB : polynomial_l1_norm_height) {g : ℕ} (hS : 𝓛.size_parameter_class g) (a l : σ ⊕ Fin r) :
    main_estimates_and_descent (2 * g) (modified_jacobian_matrix 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [modified_jacobian_matrix, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact degree_bound_ite_constant hB _ _
    · simp only [modified_jacobian_matrix, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact height_rename_preserves hB (degree_pderiv hB (hS.2.1 j) (.inr l')) _
      · exact of_zero_x hB _
  · exact degree_pderiv hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem of_jacobian_degree_bound_4 (hB : polynomial_l1_norm_height) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    main_estimates_and_descent (2 * g) (constraint_indicator_vector 𝓛 k a) := by
  rcases a with j | i'
  · exact degree_bound_ite_constant hB _ _
  · exact of_zero_x hB _

theorem V_matrix_jacobian_identity (h_extra_6 : etale_point_data 𝓛 c₀ x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim c₀ x) (jacobian_matrix_def_jacobian_degree_height 𝓛 a l) * V i l = aeval (Sum.elim c₀ x) (sigma_indicator_vector 𝓛 i a) := by
  rcases a with j | i'
  · simp [jacobian_matrix_def_jacobian_degree_height, sigma_indicator_vector, apply_ite, h_extra_6.dual i j]
  · simpa [jacobian_matrix_def_jacobian_degree_height, sigma_indicator_vector, aeval_split_sum_elim] using h_extra_6.tangent i i'

theorem V_kernel_trivial (h_extra_6 : etale_point_data 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F)
    (hu : ∀ a, ∑ l, aeval (Sum.elim c₀ x) (jacobian_matrix_def_jacobian_degree_height 𝓛 a l) * u l = 0) : u = 0 := by
  refine jacobian_nondegenerate_implies_zero 𝓛 h_extra_6 u (fun j => ?_) (fun i => ?_)
  · simpa [jacobian_matrix_def_jacobian_degree_height, apply_ite] using hu (.inl j)
  · simpa only [jacobian_matrix_def_jacobian_degree_height, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)

theorem A_matrix_jacobian_identity (h_extra_6 : etale_point_data 𝓛 c₀ x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim c₀ x) (modified_jacobian_matrix 𝓛 a l) * A k l = aeval (Sum.elim c₀ x) (constraint_indicator_vector 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [modified_jacobian_matrix, constraint_indicator_vector, apply_ite, h_extra_6.rational_independence_exponentiation k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have kernel_nonzero : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (h_extra_6.shift_le_x k).2 j hj
      simp only [aeval_split_sum_elim] at h
      simp only [modified_jacobian_matrix, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [constraint_indicator_vector, kernel_nonzero, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [modified_jacobian_matrix, constraint_indicator_vector, aeval_split_sum_elim] using (h_extra_6.shift_le_x k).1 i'

theorem generalized_kernel_trivial (h_extra_6 : etale_point_data 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F)
    (hu : ∀ a, ∑ l, aeval (Sum.elim c₀ x) (modified_jacobian_matrix 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine h_extra_6.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [modified_jacobian_matrix, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [modified_jacobian_matrix, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type,
          Sum.elim_inr,
        Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, aeval_rename,
            Sum.elim_comp_map] at h
      simp only [aeval_pderiv_R, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact jacobian_nondegenerate_implies_zero 𝓛 h_extra_6 u (fun j => congrFun hσ j)
    (fun i => by simpa only [modified_jacobian_matrix, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))

end jacobian_degree_bound

open jacobian_degree_bound in
theorem main_theorem_implication_chain_lifting : jacobian_degree_bound := by
  intro hB hC σ _ _ r g 𝓛 F _ c₀
    x V A hS h_extra_6 l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤
      aux_bound_ng (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, aux_bound_ng]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact bounded_degree_monotone_jacobian_degree_bounds hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ F (Sum.elim c₀ x) (jacobian_matrix_def_jacobian_degree_height 𝓛)
        (sigma_indicator_vector 𝓛 i)
      (V i) (jacobian_entry_degree_bound hB hS) (height_doubles hB g i) (V_kernel_trivial h_extra_6)
          (V_matrix_jacobian_identity h_extra_6 i) l)
  · exact bounded_degree_monotone_jacobian_degree_bounds hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ F (Sum.elim c₀ x) (modified_jacobian_matrix 𝓛)
        (constraint_indicator_vector 𝓛 k)
      (A k) (of_jacobian_degree_bound_3 hB hS) (of_jacobian_degree_bound_4 hB g k) (generalized_kernel_trivial h_extra_6)
          (A_matrix_jacobian_identity h_extra_6 k) l)

end bounded_height_framework.field_jacobian_criterion_main.auxiliary_structure_system_frame

end
