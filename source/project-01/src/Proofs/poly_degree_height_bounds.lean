import Proofs.solution_lifting_property

noncomputable section
namespace bounded_height_framework_2.field_jacobian_criterion_main.cone_data_transcendence_cone_existence
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.One
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)
open bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
variable {F : Type} [Field F]

namespace degree_height_transfer

theorem poly_degree_monotone_algebraic_independence_bounding (hB : polynomial_l1_norm_height) {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : g ≤ g')
    (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P := (hB ι ι g g' P P).1 h hP

theorem coeff_bound_variable_coefficient_bound_shift (hB : polynomial_l1_norm_height) {ι : Type} (i : ι) : bounded_height_number_field_conditions 1 (X i : MvPolynomial ι ℤ) :=
  (hB ι ι 0 0 0 0).2.2.1 i

theorem coeff_bound_zero_coefficient_bound_shift (hB : polynomial_l1_norm_height) {ι : Type} (g : ℕ) : bounded_height_number_field_conditions g (0 : MvPolynomial ι ℤ) :=
  (hB ι ι g g 0 0).2.1

theorem one_has_property (hB : polynomial_l1_norm_height) {ι : Type} (g : ℕ) : bounded_height_number_field_conditions g (1 : MvPolynomial ι ℤ) := by
  simpa using (hB ι ι g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem degree_neg_height_degree_bounds_2 (hB : polynomial_l1_norm_height) {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (hP : bounded_height_number_field_conditions g P) :
    bounded_height_number_field_conditions g (-P) := (hB ι ι g g P P).2.2.2.2.1 hP

theorem degree_add_height_degree_bounds_2 (hB : polynomial_l1_norm_height) {ι : Type} {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : bounded_height_number_field_conditions g P)
    (hQ : bounded_height_number_field_conditions g Q) : bounded_height_number_field_conditions (g + 1) (P + Q) := (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem degree_pderiv (hB : polynomial_l1_norm_height) {ι : Type} [DecidableEq ι] {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : bounded_height_number_field_conditions g P) (i : ι) : bounded_height_number_field_conditions (2 * g) (pderiv i P) := by
  convert (hB ι ι g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem height_rename_height_degree_bounds_2 (hB : polynomial_l1_norm_height) {ι τ : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (f : ι → τ)
    (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (rename f P) := (hB ι τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem height_matrix_det_bound (hB : polynomial_l1_norm_height) {ι τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial ι ℤ)) (h : ∀ i j, bounded_height_number_field_conditions g (M i j)) :
    bounded_height_number_field_conditions (card τ * (g + card τ)) M.det := (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem height_coeff_sumAlgEquiv (hB : polynomial_l1_norm_height) {ι τ : Type} {g : ℕ} (R : MvPolynomial (ι ⊕ τ) ℤ) (hR : bounded_height_number_field_conditions g R)
    (a : ι →₀ ℕ) : bounded_height_number_field_conditions g ((sumAlgEquiv ℤ ι τ R).coeff a) := (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR a

theorem degree_lower_bounds {N g W D l' : ℕ} : g ≤ combined_degree_bound_height_bound_main_4 N g W D l' := by
  unfold combined_degree_bound_height_bound_main_4 aux_bound_ng
  have : g ≤ (N + 1) * (2 * g + N + 2) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  omega

theorem quadratic_lower_bound_height_degree_bounds_2 {N g W D l' a : ℕ} (ha : a ≤ N) : a * (2 * g + a) + 2 ≤ combined_degree_bound_height_bound_main_4 N g W D l' := by
  unfold combined_degree_bound_height_bound_main_4 aux_bound_ng
  have : a * (2 * g + a) ≤ (N + 1) * (2 * g + N + 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem aeval_split_sum_elim {γ ι S : Type} [CommRing S] (c : γ → S) (y : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    ring_hom_from_pq c y P = aeval (Sum.elim c y) P := by
  simp [ring_hom_from_pq, aeval_def, algebraMap_int_eq]

theorem aeval_rename_sumElim_eq {γ ι Ξ S : Type} [CommRing S] (pt : ι → Ξ) (a : γ → S) (b : Ξ → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim a b) (rename (Sum.map id pt) P) = ring_hom_from_pq a (b ∘ pt) P := by
  have h : Sum.elim a b ∘ Sum.map id pt = Sum.elim a (b ∘ pt) := by
    funext k
    cases k <;> rfl
  rw [aeval_rename, aeval_split_sum_elim, h]

theorem transfer {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : polynomial_l1_norm_height) {G : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S} (hI : algebraic_specialization_preservation G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : bounded_height_number_field_conditions G P) (h0 : ring_hom_from_pq c₀ (q ∘ pt) P = 0) :
    ring_hom_from_pq c (v ∘ pt) P = 0 := by
  rw [← aeval_rename_sumElim_eq]
  exact hI _ (height_rename_height_degree_bounds_2 hB _ hP) (by rw [aeval_rename_sumElim_eq]; exact h0)

theorem transfer_with_witness {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : polynomial_l1_norm_height) {G B : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S} (hI : algebraic_specialization_preservation G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : bounded_height_number_field_conditions B P) (h_bound_ge : B + 2 ≤ G) (p : Ξ)
    (hp : q p = ring_hom_from_pq c₀ (q ∘ pt) P) : ring_hom_from_pq c (v ∘ pt) P = v p := by
  have hb : bounded_height_number_field_conditions (B + 1) (rename (Sum.map id pt) P) :=
    height_rename_height_degree_bounds_2 hB _ (poly_degree_monotone_algebraic_independence_bounding hB (by omega) hP)
  have hX : bounded_height_number_field_conditions (B + 1) (-X (Sum.inr p) : MvPolynomial (γ ⊕ Ξ) ℤ) :=
    degree_neg_height_degree_bounds_2 hB (poly_degree_monotone_algebraic_independence_bounding hB (by omega) (coeff_bound_variable_coefficient_bound_shift hB _))
  have h := hI _ (poly_degree_monotone_algebraic_independence_bounding hB h_bound_ge (degree_add_height_degree_bounds_2 hB hb hX)) (by
    rw [map_add, map_neg, aeval_rename_sumElim_eq, aeval_X, Sum.elim_inr, ← hp, add_neg_cancel])
  rw [map_add, map_neg, aeval_rename_sumElim_eq, aeval_X, Sum.elim_inr, add_neg_eq_zero] at h
  exact h

theorem subst_eq_map_aeval_sumAlgEquiv {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) :
    subst c P = map (aeval c).toRingHom (sumAlgEquiv ℤ τ γ (rename Sum.swap P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem subst_coeff_eq_aeval_coeff_height_degree_bounds_2 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) (m : τ →₀ ℕ) :
    (subst c P).coeff m = aeval c ((sumAlgEquiv ℤ τ γ (rename Sum.swap P)).coeff m) := by
  rw [subst_eq_map_aeval_sumAlgEquiv, coeff_map]
  rfl

theorem eval_subst_eq_height_degree_bounds_2 {γ τ S : Type} [CommRing S] (c : γ → S) (y : τ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) :
    eval y (subst c P) = ring_hom_from_pq c y P := by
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

theorem eval_jacobian_determinant_height_degree_bounds_2 {γ σ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq σ] {r : ℕ} (c : γ → S)
    (ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ) (y : σ ⊕ Fin r → S) :
    eval y (det_ratio_def fun i => subst c (ρ i)) =
      ring_hom_from_pq c y (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
  have h : (det_ratio_def fun i => subst c (ρ i)) =
      subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
    rw [det_ratio_def, show subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det =
      (aeval (Sum.elim (fun k => C (c k)) X) : MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ →ₐ[ℤ] MvPolynomial (σ ⊕ Fin r) S).toRingHom
        (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det from rfl, RingHom.map_det]
    congr 1
    funext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact pderiv_subst_commute_jacobian_degree_bounds c (Sum.inr j) (ρ i)
  rw [h, eval_subst_eq_height_degree_bounds_2]

theorem det_eval_commutes_with {γ σ S : Type} [CommRing S] [Fintype σ] [DecidableEq σ] [DecidableEq γ] (E : Finset σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (c : γ → S) (y : σ → S) :
    ring_hom_from_pq c y (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else pderiv (Sum.inr j) (R i)).det =
      (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else ring_hom_from_pq c y (pderiv (Sum.inr j) (R i))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem name_map_surjectivity {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' δ g W D l' : ℕ} {𝓛 : system_data σ r} {c₀ : 𝓛.γ → F}
    {𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F} {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F} {nm : Ξ → Φ}
    (h : lifting_data_height_bound_main_4 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm) (l : σ ⊕ Fin r) : ∃ p, 𝒩.name.x l = some (nm p) := by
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
theorem lifting_property_holds_height_bound_main_4 : degree_height_transfer := by
  intro hB σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c T v h hI ratio_le_sum_cross hT z
  classical
  choose pt existence_special_eigenvector using name_map_surjectivity h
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
    exact ratio_le_sum_cross _
  · rw [hz]
    exact transfer hB hI pt _ (poly_degree_monotone_algebraic_independence_bounding hB hG (h.size.2.2 i)) (by rw [← hx]; exact h.point.zero i)
  · apply Finset.sup_le
    intro m hm
    by_contra hlt
    have e₀ := subst_coeff_eq_aeval_coeff_height_degree_bounds_2 c₀ (𝓛.ρ i) m
    have e₁ := subst_coeff_eq_aeval_coeff_height_degree_bounds_2 c (𝓛.ρ i) m
    have h0 : aeval c₀ ((sumAlgEquiv ℤ (σ ⊕ Fin r) 𝓛.γ (rename Sum.swap (𝓛.ρ i))).coeff m) = 0 := by
      rw [← e₀]
      by_contra kernel_nonzero
      exact hlt (le_trans (le_totalDegree (mem_support_iff.2 kernel_nonzero)) (h.degree i))
    have hQ := height_coeff_sumAlgEquiv hB _ (height_rename_height_degree_bounds_2 hB Sum.swap (h.size.2.2 i)) m
    have h1 := hI (rename Sum.inl _) (poly_degree_monotone_algebraic_independence_bounding hB hG (height_rename_height_degree_bounds_2 hB Sum.inl hQ))
      (by rw [aeval_rename, Sum.elim_comp_inl]; exact h0)
    rw [aeval_rename, Sum.elim_comp_inl, ← e₁] at h1
    exact mem_support_iff.1 hm h1
  · obtain ⟨p, hp⟩ := h.jacobian
    have left_kernel_of_one_minus_eps := height_matrix_det_bound hB (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))
      (fun i _ => degree_pderiv hB (h.size.2.2 i) _)
    rw [Fintype.card_fin] at left_kernel_of_one_minus_eps
    rw [eval_jacobian_determinant_height_degree_bounds_2, hz, transfer_with_witness hB hI pt _ left_kernel_of_one_minus_eps (quadratic_lower_bound_height_degree_bounds_2 (by omega)) p
      (by rw [← hx, ← eval_jacobian_determinant_height_degree_bounds_2, ← coe_aeval_eq_eval]; exact hp)]
    exact ratio_le_sum_cross _
  · have h0 : eval (x ∘ Sum.inl) (subst c₀ (𝓛.R i)) = 0 := by
      have h0 := h.point.etale.1 i hi
      rw [aeval_def, Algebra.algebraMap_self] at h0
      exact h0
    rw [eval_subst_eq_height_degree_bounds_2, hx] at h0
    rw [hz]
    exact transfer hB hI (pt ∘ Sum.inl) _ (poly_degree_monotone_algebraic_independence_bounding hB hG (h.size.2.1 i)) h0
  · obtain ⟨p, hp⟩ := h.etale
    have hE := height_matrix_det_bound hB (g := 2 * g) (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then
        (if i = j then (1 : MvPolynomial (𝓛.γ ⊕ σ) ℤ) else 0) else pderiv (Sum.inr j) (𝓛.R i))
      (fun i j => by
        simp only [Matrix.of_apply]
        split_ifs
        · exact one_has_property hB _
        · exact coeff_bound_zero_coefficient_bound_shift hB _
        · exact degree_pderiv hB (h.size.2.1 i) _)
    rw [hx] at hp
    have e := transfer_with_witness hB hI (pt ∘ Sum.inl) _ hE (quadratic_lower_bound_height_degree_bounds_2 (by omega)) p
      (by rw [det_eval_commutes_with]; exact hp)
    rw [hz, ← det_eval_commutes_with]
    exact (congrArg IsUnit e).mpr (ratio_le_sum_cross (nm p))

end bounded_height_framework_2.field_jacobian_criterion_main.cone_data_transcendence_cone_existence
