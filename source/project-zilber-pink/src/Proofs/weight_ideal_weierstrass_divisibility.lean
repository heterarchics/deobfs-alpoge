module
public import Proofs.witt_vector_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open bounded_height_framework.height_bound_implications.Core (matrix_system_scalar)

variable {p : ℕ} {m : ℕ}

section weighted_homogeneous_support_condition

private lemma zero_poly_is_in_ideal {ι S : Type} [CommRing S] (w : ℕ) :
    weighted_homogeneous_support_condition p m w (0 : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) := by
  intro a ha; simp at ha

private lemma weight_monotone_number_field_approximation_and_witt_vectors {ι S : Type} [CommRing S] {w w' : ℕ} (h : w' ≤ w)
    {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1} (hP : weighted_homogeneous_support_condition p m w P) : weighted_homogeneous_support_condition p m w' P :=
  fun a ha => h.trans (hP a ha)

private lemma valuation_additive_number_field_approximation_and_witt_vectors {ι S : Type} [CommRing S] {w : ℕ} {P Q : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1}
    (hP : weighted_homogeneous_support_condition p m w P) (hQ : weighted_homogeneous_support_condition p m w Q) : weighted_homogeneous_support_condition p m w (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma ideal_closed_under_negation {ι S : Type} [CommRing S] {w : ℕ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1}
    (hP : weighted_homogeneous_support_condition p m w P) : weighted_homogeneous_support_condition p m w (-P) := by
  intro a ha; rw [support_neg] at ha; exact hP a ha

private lemma ideal_closed_under_subtraction {ι S : Type} [CommRing S] {w : ℕ} {P Q : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1}
    (hP : weighted_homogeneous_support_condition p m w P) (hQ : weighted_homogeneous_support_condition p m w Q) : weighted_homogeneous_support_condition p m w (P - Q) := by
  rw [sub_eq_add_neg]; exact valuation_additive_number_field_approximation_and_witt_vectors hP (ideal_closed_under_negation hQ)

private lemma weierstrass_congruence_mul {ι S : Type} [CommRing S] {w w' : ℕ} {P Q : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1}
    (hP : weighted_homogeneous_support_condition p m w P) (hQ : weighted_homogeneous_support_condition p m w' Q) : weighted_homogeneous_support_condition p m (w + w') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma weierstrass_divisibility_mul {ι S : Type} [CommRing S] {w : ℕ} (P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1)
    {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1} (hQ : weighted_homogeneous_support_condition p m w Q) : weighted_homogeneous_support_condition p m w (P * Q) := by
  simpa using weierstrass_congruence_mul (w := 0) (fun a _ => Nat.zero_le _) hQ

private lemma weierstrass_congruence_sum {ι S γ : Type} [CommRing S] {w : ℕ} (s : Finset γ)
    (f : γ → main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) (h : ∀ k ∈ s, weighted_homogeneous_support_condition p m w (f k)) :
    weighted_homogeneous_support_condition p m w (∑ k ∈ s, f k) :=
  Finset.sum_induction f (weighted_homogeneous_support_condition p m w) (fun _ _ => valuation_additive_number_field_approximation_and_witt_vectors) (zero_poly_is_in_ideal w) h

private lemma weierstrass_divisibility_pow {ι S : Type} [CommRing S] {w : ℕ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1}
    (hP : weighted_homogeneous_support_condition p m w P) (k : ℕ) : weighted_homogeneous_support_condition p m (k * w) (P ^ k) := by
  induction k with
  | zero => intro a _; simp
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact weierstrass_congruence_mul ih hP

private lemma weierstrass_divisibility_prod {ι S γ : Type} [CommRing S] (s : Finset γ) (w : γ → ℕ)
    (f : γ → main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) (h : ∀ k ∈ s, weighted_homogeneous_support_condition p m (w k) (f k)) :
    weighted_homogeneous_support_condition p m (∑ k ∈ s, w k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro a _; simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.prod_insert hk]
    exact weierstrass_congruence_mul (h k (Finset.mem_insert_self k s))
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))

private lemma weight_eq_sum_2 {ι : Type} (a : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) →₀ ℕ) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => finsupp_p_weight p m v.1.2) a =
      ∑ v ∈ a.support, a v * finsupp_p_weight p m v.1.2 := by
  rw [Finsupp.weight_apply, Finsupp.sum]; rfl

private lemma weight_function_positive_weighted_degree_ideal [Fact p.Prime] {j : ℕ} (hj : j < m + 1) : 0 < finsupp_p_weight p m j :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by omega)

private lemma weierstrass_divisibility_X {ι S : Type} [CommRing S] (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) :
    weighted_homogeneous_support_condition p m (finsupp_p_weight p m v.1.2) (X v : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) := by
  classical
  intro a ha
  have ha' := support_monomial_subset (s := Finsupp.single v 1) (a := (1 : S)) ha
  rw [Finset.mem_singleton] at ha'
  subst ha'
  simp [weight_eq_sum_2]

private lemma weierstrass_divisibility_zero_const_coeff [Fact p.Prime] {ι S : Type} [CommRing S] {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1}
    (h : constantCoeff P = 0) : weighted_homogeneous_support_condition p m 1 P := by
  classical
  intro a ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [mem_support_iff] at ha
    exact ha (by rw [← h, constantCoeff_eq])
  obtain ⟨v, boolean_component_weight⟩ := Finsupp.ne_iff.mp ha0
  have hv' : v ∈ a.support := Finsupp.mem_support_iff.mpr boolean_component_weight
  rw [weight_eq_sum_2]
  refine le_trans ?_ (Finset.single_le_sum (f := fun v => a v * finsupp_p_weight p m v.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero boolean_component_weight (weight_function_positive_weighted_degree_ideal v.2).ne')

private lemma weierstrass_divisibility_map_coeff {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) : weighted_homogeneous_support_condition p m (finsupp_p_weight p m v.1.2) (linear_combination_of_evaluations p m J (X v)) := by
  rw [linear_combination_of_evaluations, aeval_X]
  exact weierstrass_congruence_sum _ _ fun k _ => weierstrass_divisibility_mul _ (weierstrass_divisibility_X (S := S) ⟨(k, v.1.2), v.2⟩)

private lemma weierstrass_divisibility_eval2 {κ₁ ι S A : Type} [CommRing S] [CommRing A]
    (φ : A →+* main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) (g : tree_node_tree_pullback_submodule (fun _ : κ₁ => m + 1) → main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1)
    (s : ℕ) (hg : ∀ v, weighted_homogeneous_support_condition p m (finsupp_p_weight p m v.1.2 + s) (g v)) {w : ℕ} (hw : 0 < w)
    {P : main_hypotheses_bundle_automorphic_transfer_framework_2 A fun _ : κ₁ => m + 1} (hP : weighted_homogeneous_support_condition p m w P) : weighted_homogeneous_support_condition p m (w + s) (eval₂ φ g P) := by
  classical
  rw [P.as_sum, eval₂_sum]
  refine weierstrass_congruence_sum _ _ fun d hd => ?_
  rw [eval₂_monomial]
  refine weierstrass_divisibility_mul _ ?_
  have diagonal_neg_3 := hP d hd
  have moller_character_formula : d ≠ 0 := by rintro rfl; simp at diagonal_neg_3; omega
  obtain ⟨v0, cons_le_sum_pairs⟩ := Finsupp.support_nonempty_iff.mpr moller_character_formula
  rw [Finsupp.prod]
  refine weight_monotone_number_field_approximation_and_witt_vectors ?_ (weierstrass_divisibility_prod d.support (fun v => d v * (finsupp_p_weight p m v.1.2 + s))
    (fun v => g v ^ d v) fun v _ => weierstrass_divisibility_pow (hg v) (d v))
  have h1 : s ≤ ∑ v ∈ d.support, d v * s :=
    le_trans (Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp cons_le_sum_pairs)))
      (Finset.single_le_sum (f := fun v => d v * s) (fun _ _ => Nat.zero_le _) cons_le_sum_pairs)
  rw [weight_eq_sum_2] at diagonal_neg_3
  simp only [mul_add, Finset.sum_add_distrib]
  omega

end weighted_homogeneous_support_condition

section Witt
variable [Fact p.Prime]

private lemma witt_vector_truncate_eq_of_coeff_eq {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : ∀ i ≤ j, a.coeff i = a'.coeff i) :
    WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a' := by
  ext i; simp only [WittVector.coeff_truncate]; exact h i (by omega)

private lemma witt_vector_coeff_of_truncate_eq {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a') :
    a.coeff j = a'.coeff j := by
  have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, Nat.lt_succ_self j⟩ z) h
  simpa [WittVector.coeff_truncate] using this

private lemma witt_vector_sub_coeff_low {R : Type} [CommRing R] (a b : WittVector p R) {j : ℕ}
    (h : ∀ i ≤ j, b.coeff i = 0) : (a - b).coeff j = a.coeff j := by
  apply witt_vector_coeff_of_truncate_eq
  have hb : WittVector.truncate (j + 1) b = WittVector.truncate (j + 1) 0 :=
    witt_vector_truncate_eq_of_coeff_eq fun i hi => by rw [h i hi, WittVector.zero_coeff]
  rw [map_sub, hb, map_zero, sub_zero]

omit [Fact p.Prime] in
private lemma witt_vector_X_coeff {ι S : Type} [CommRing S] (k : ι) {j : ℕ} (hj : j < m + 1) :
    (teichm_ller_lift p (fun _ : ι => m + 1) S k).coeff j = X ⟨(k, j), hj⟩ := by
  simp [teichm_ller_lift, WittVector.coeff_mk, show j ≤ m by omega]

private lemma coeff_zero_eval_power_series {ι S : Type} [CommRing S] (x : ι → WittVector p S)
    (f : MvPolynomial ι (WittVector p S)) :
    (eval x f).coeff 0 = eval₂ WittVector.constantCoeff (fun l => (x l).coeff 0) f := by
  change WittVector.constantCoeff (eval₂ (RingHom.id _) x f) = _
  rw [eval₂_comp_left]; rfl

end Witt

section Newton
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]

omit [Fact p.Prime] in
private lemma positive_weight_implies_zero_constant_coeff {ι S : Type} [CommRing S] {w : ℕ} (hw : 0 < w)
    {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1} (h : weighted_homogeneous_support_condition p m w P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra h'
  have := h 0 (mem_support_iff.mpr h')
  simp at this
  omega

private lemma wit_add_coeff_vanishes (bracket_scaled : wit_jacobian_composition) {κ : Type} (s : ℕ)
    (a b : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1))
    (ha : ∀ j ≤ m, weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + s) (a.coeff j))
    (hb : ∀ j ≤ m, weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + s) (b.coeff j)) (j : ℕ) (hj : j ≤ m) :
    weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + 1 + s) ((a + b).coeff j - a.coeff j - b.coeff j) := by
  classical
  have hj1 : j < m + 1 := by omega
  obtain ⟨h1, h2⟩ := bracket_scaled p m Ω (Fin 2) (Fin 2) 0 fun l k => if l = k then 1 else 0
  have hz : (fun l => WittVector.map (C : Ω →+* main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : Fin 2 => m + 1)
      ((0 : triplet_structure p (Fin 2) Ω) l) + ∑ k, WittVector.teichmuller p
        (C (if l = k then (1 : Ω) else 0)) * teichm_ller_lift p (fun _ : Fin 2 => m + 1) Ω k) =
      teichm_ller_lift p (fun _ : Fin 2 => m + 1) Ω := by
    funext l
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  rw [hz] at h1
  have h3 : weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + 1)
      ((eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : Fin 2 => m + 1) Ω) (X 0 + X 1) -
        WittVector.map C (eval (0 : triplet_structure p (Fin 2) Ω) (X 0 + X 1))).coeff j -
        linear_combination_of_evaluations p m (fun (_ : Unit) k => ∑ l,
          (eval (0 : triplet_structure p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
            (if l = k then (1 : Ω) else 0)) (X ⟨((), j), hj1⟩)) :=
    h2 _ h1 Unit (fun _ => X 0 + X 1) ⟨((), j), hj1⟩
  have h4 : weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + 1)
      ((teichm_ller_lift p (fun _ : Fin 2 => m + 1) Ω 0 + teichm_ller_lift p (fun _ : Fin 2 => m + 1) Ω 1).coeff j -
        (X ⟨(0, j), hj1⟩ + X ⟨(1, j), hj1⟩)) := by
    have hcol : ∀ k : Fin 2, (∑ l, (eval (0 : triplet_structure p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
        (if l = k then (1 : Ω) else 0)) = 1 := by
      intro k; fin_cases k <;> simp [pderiv_X]
    convert h3 using 2
    · simp
    · rw [linear_combination_of_evaluations]
      refine Eq.symm ((aeval_X _ _).trans ?_)
      simp only [hcol, one_pow, map_one, one_mul, Fin.sum_univ_two]
  set g : tree_node_tree_pullback_submodule (fun _ : Fin 2 => m + 1) → main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 = 0 then a.coeff v.1.2 else b.coeff v.1.2 with hg
  have hgA : ∀ v, weighted_homogeneous_support_condition p m (finsupp_p_weight p m v.1.2 + s) (g v) := fun v => by
    have : v.1.2 < m + 1 := v.2
    simp only [hg]
    split_ifs
    · exact ha _ (by omega)
    · exact hb _ (by omega)
  have h5 := weierstrass_divisibility_eval2 C g s hgA (by omega) h4
  have hu : ∀ (k : Fin 2) (c : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1)),
      (∀ i (hi : i < m + 1), g ⟨(k, i), hi⟩ = c.coeff i) →
      WittVector.truncate (j + 1) (WittVector.map (eval₂Hom C g)
        (teichm_ller_lift p (fun _ : Fin 2 => m + 1) Ω k)) = WittVector.truncate (j + 1) c := by
    intro k c hc
    apply witt_vector_truncate_eq_of_coeff_eq
    intro i hi
    rw [WittVector.map_coeff, witt_vector_X_coeff k (by omega), coe_eval₂Hom]
    exact (eval₂_X _ _ _).trans (hc i (by omega))
  have hsum : eval₂ C g ((teichm_ller_lift p (fun _ : Fin 2 => m + 1) Ω 0 +
      teichm_ller_lift p (fun _ : Fin 2 => m + 1) Ω 1).coeff j) = (a + b).coeff j := by
    rw [← coe_eval₂Hom, ← WittVector.map_coeff]
    apply witt_vector_coeff_of_truncate_eq
    rw [map_add, map_add, map_add, hu 0 a (fun i hi => by simp [hg]),
      hu 1 b (fun i hi => by simp [hg])]
  have e0 : eval₂ C g (X ⟨(0, j), hj1⟩) = a.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  have e1 : eval₂ C g (X ⟨(1, j), hj1⟩) = b.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  convert h5 using 1
  simp only [eval₂_sub, eval₂_add, e0, e1, hsum]
  ring

omit [CharP Ω p] in
private lemma eval_map_constant_coeff {ι κ : Type} (x : triplet_structure p ι Ω)
    (x' : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1))
    (hx : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0)
    (f : MvPolynomial ι (WittVector p Ω)) :
    constantCoeff ((eval x' (f.map (WittVector.map C))).coeff 0) = (eval x f).coeff 0 := by
  rw [coeff_zero_eval_power_series, coeff_zero_eval_power_series, eval₂_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun a => by simp [WittVector.map_coeff]
  · funext l; simp [hx]

omit [CharP Ω p] in
private lemma lift_constant_coeff {ι κ : Type} [Fintype κ] {x : triplet_structure p ι Ω} {J : ι → κ → Ω}
    {x' : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1)} (h : diophantine_height_bounds p m x J x') (l : ι) :
    constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
  have h0 : weighted_homogeneous_support_condition p m (finsupp_p_weight p m 0 + 1)
      ((x' l - WittVector.map C (x l)).coeff 0 - linear_combination_of_evaluations p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) :=
    h ⟨(l, 0), Nat.succ_pos m⟩
  have e0 := positive_weight_implies_zero_constant_coeff (by omega) h0
  have e1 := positive_weight_implies_zero_constant_coeff (weight_function_positive_weighted_degree_ideal (p := p) (m := m) (j := 0) (Nat.succ_pos m))
    (weierstrass_divisibility_map_coeff (S := Ω) J ⟨(l, 0), Nat.succ_pos m⟩)
  have e2 : (x' l - WittVector.map C (x l)).coeff 0 = (x' l).coeff 0 - C ((x l).coeff 0) := by
    simpa [WittVector.map_coeff] using
      map_sub WittVector.constantCoeff (x' l) (WittVector.map C (x l))
  rw [map_sub, e1, sub_zero, e2, map_sub, constantCoeff_C] at e0
  exact sub_eq_zero.mp e0

private lemma matrix_inverse_extension {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (D : ι → ι → F)
    (h : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * D i l = 0) → v = 0) :
    ∃ M : ι → ι → F, (∀ l k, k ∈ T → M l k = 0) ∧
      ∀ i ∉ T, ∀ k ∉ T, ∑ l, D i l * M l k = if i = k then 1 else 0 := by
  classical
  let A : Matrix ι ι F := Matrix.of fun i l => if i ∈ T then (if i = l then 1 else 0) else D i l
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v boolean_component_weight
    have hv' : ∀ i, (A.mulVec v) i = 0 := fun i => congrFun boolean_component_weight i
    apply h v
    · intro l hl; have := hv' l; simpa [A, Matrix.mulVec, dotProduct, hl] using this
    · intro i hi; have := hv' i; simpa [A, Matrix.mulVec, dotProduct, hi, mul_comm] using this
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  choose w hw using fun k : ι => hsurj (fun i => if i = k then (1 : F) else 0)
  refine ⟨fun l k => if k ∈ T then 0 else w k l, fun l k hk => by simp [hk],
    fun i hi k hk => ?_⟩
  have := congrFun (hw k) i
  simpa [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hi, hk] using this

end Newton

section Step
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]

private lemma hensel_lemma_base_case (bracket_scaled : wit_jacobian_composition) {ι κ : Type} [Fintype ι] [Fintype κ] (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : triplet_structure p ι Ω) (J : ι → κ → Ω)
    (hz : ∀ i ∉ T, matrix_system_scalar (m + 1) (eval x (ρ i)) 0)
    (left_kernel_of_one_minus_eps : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) :
    ∃ x' : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1), diophantine_height_bounds p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
      weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + 1) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
  obtain ⟨h1, h2⟩ := bracket_scaled p m Ω ι κ x J
  refine ⟨_, h1, fun i hi j hj => ?_⟩
  have hj1 : j < m + 1 := by omega
  have h : weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + 1)
      ((eval₂ (WittVector.map C) _ (ρ i) - WittVector.map C (eval x (ρ i))).coeff j -
        linear_combination_of_evaluations p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
          (X ⟨(i, j), hj1⟩)) := h2 _ h1 ι ρ ⟨(i, j), hj1⟩
  have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h_linear_map : linear_combination_of_evaluations p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
      (X ⟨(i, j), hj1⟩) = 0 := by
    rw [linear_combination_of_evaluations]
    refine (aeval_X _ _).trans ?_
    simp [left_kernel_of_one_minus_eps i hi, zero_pow hp0]
  rw [h_linear_map, sub_zero, witt_vector_sub_coeff_low] at h
  · exact h
  · intro i' hi'
    rw [WittVector.map_coeff, hz i hi i' (by omega), WittVector.zero_coeff, map_zero]

private lemma hensel_lemma_inductive_step (bracket_scaled : wit_jacobian_composition) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : triplet_structure p ι Ω) (J : ι → κ → Ω)
    (M : ι → ι → Ω) (h_le_submodule : ∀ l k, k ∈ T → M l k = 0)
    (hM : ∀ i ∉ T, ∀ k ∉ T,
      ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * M l k = if i = k then 1 else 0)
    (s : ℕ) (hs : 1 ≤ s) (x' : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1)) (hx' : diophantine_height_bounds p m x J x')
    (hE : ∀ i ∉ T, ∀ j ≤ m,
      weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + s) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)) :
    ∃ x'' : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1), diophantine_height_bounds p m x J x'' ∧ ∀ i ∉ T, ∀ j ≤ m,
      weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + (s + 1))
        ((eval₂ (WittVector.map C) x'' (ρ i)).coeff j) := by
  set E : ι → WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1) :=
    fun i => eval₂ (WittVector.map C) x' (ρ i) with h_e_def_2
  have h_k_exists_3 : ∀ i ∉ T, ∀ j ≤ m, weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + s) ((E i).coeff j) := hE
  set c : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) → main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 ∈ T then 0 else -(E v.1.1).coeff v.1.2 with hc
  have hermitian_matrix_eq : ∀ v, weighted_homogeneous_support_condition p m (finsupp_p_weight p m v.1.2 + s) (c v) := by
    intro v
    have boolean_component_weight : v.1.2 < m + 1 := v.2
    simp only [hc]
    split_ifs with h
    · exact zero_poly_is_in_ideal _
    · exact ideal_closed_under_negation (h_k_exists_3 _ h _ (by omega))
  have decode_ne_c : ∀ k j (hj1 : j < m + 1), weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + s) (c ⟨(k, j), hj1⟩) :=
    fun k j hj1 => hermitian_matrix_eq _
  set σ : (main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1) fun _ : ι => m + 1) →+* main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1 :=
    eval₂Hom (RingHom.id _) c with hσ
  have h_sigma_6 : ∀ {w : ℕ} (_ : 0 < w) {P : main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1) fun _ : ι => m + 1},
      weighted_homogeneous_support_condition p m w P → weighted_homogeneous_support_condition p m (w + s) (σ P) :=
    fun hw _ hP => weierstrass_divisibility_eval2 (RingHom.id _) c s hermitian_matrix_eq hw hP
  have witt_vector_prop_2 : ∀ y : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1),
      WittVector.map σ (WittVector.map C y) = y := fun y =>
    WittVector.ext fun n => by simp [WittVector.map_coeff, hσ]
  have automorphic_transfer_2 : ∀ (K : ι → ι → main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1) (l : ι) (j : ℕ) (hj : j < m + 1),
      σ (linear_combination_of_evaluations p m K (X ⟨(l, j), hj⟩)) = ∑ k, K l k ^ p ^ j * c ⟨(k, j), hj⟩ := by
    intro K l j hj
    rw [linear_combination_of_evaluations]
    refine (congrArg σ (aeval_X _ _)).trans ?_
    simp only [hσ, map_sum, map_mul, coe_eval₂Hom, eval₂_C, RingHom.id_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (eval₂_X _ _ _)
  set J' : ι → ι → main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1 := fun l k => C (M l k) with hJ'
  set galois_group_representation : ι → MvPolynomial ι (WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1)) :=
    fun i => (ρ i).map (WittVector.map C) with h_rho_bound_5
  obtain ⟨h3, hY⟩ := bracket_scaled p m (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1) ι ι x' J'
  set n0_times_c0_cubed_bound : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1) fun _ : ι => m + 1) :=
    fun l => WittVector.map C (x' l) + ∑ k, WittVector.teichmuller p (C (J' l k)) *
      teichm_ller_lift p (fun _ : ι => m + 1) (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1) k with hx3
  set G : ι → ι → main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1 :=
    fun i k => ∑ l, (eval x' (pderiv l (galois_group_representation i))).coeff 0 * J' l k with hG
  have hY' : diophantine_height_bounds p m (fun i => eval x' (galois_group_representation i)) G
      (fun i => eval₂ (WittVector.map C) n0_times_c0_cubed_bound (galois_group_representation i)) := hY n0_times_c0_cubed_bound h3 ι galois_group_representation
  have hx0 := lift_constant_coeff hx'
  refine ⟨fun l => WittVector.map σ (n0_times_c0_cubed_bound l), ?_, ?_⟩
  ·
    have hδ : ∀ l, ∀ j ≤ m,
        weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + s) ((WittVector.map σ (n0_times_c0_cubed_bound l) - x' l).coeff j) := by
      intro l j hj
      have hj1 : j < m + 1 := by omega
      have h : weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + 1)
          ((n0_times_c0_cubed_bound l - WittVector.map C (x' l)).coeff j - linear_combination_of_evaluations p m J' (X ⟨(l, j), hj1⟩)) :=
        h3 ⟨(l, j), hj1⟩
      have e1 : (WittVector.map σ (n0_times_c0_cubed_bound l) - x' l).coeff j =
          σ ((n0_times_c0_cubed_bound l - WittVector.map C (x' l)).coeff j - linear_combination_of_evaluations p m J' (X ⟨(l, j), hj1⟩)) +
            σ (linear_combination_of_evaluations p m J' (X ⟨(l, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, witt_vector_prop_2]
      rw [e1, automorphic_transfer_2]
      refine valuation_additive_number_field_approximation_and_witt_vectors (weight_monotone_number_field_approximation_and_witt_vectors (by omega) (h_sigma_6 (by omega) h)) ?_
      exact weierstrass_congruence_sum _ _ fun k _ => weierstrass_divisibility_mul _ (decode_ne_c _ _ _)
    intro v
    obtain ⟨⟨l, j⟩, hj1⟩ := v
    have h_ch_2 : j < m + 1 := hj1
    have hj : j ≤ m := by omega
    change weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + 1)
      ((WittVector.map σ (n0_times_c0_cubed_bound l) - WittVector.map C (x l)).coeff j -
        linear_combination_of_evaluations p m J (X ⟨(l, j), hj1⟩))
    have ha : ∀ j ≤ m, weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + 0)
        ((x' l - WittVector.map C (x l)).coeff j) := fun j hj => by
      have hj2 : j < m + 1 := by omega
      have h : weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + 1)
          ((x' l - WittVector.map C (x l)).coeff j - linear_combination_of_evaluations p m J (X ⟨(l, j), hj2⟩)) :=
        hx' ⟨(l, j), hj2⟩
      have h' : weighted_homogeneous_support_condition p m (finsupp_p_weight p m j) (linear_combination_of_evaluations p m J (X ⟨(l, j), hj2⟩)) := weierstrass_divisibility_map_coeff J _
      simpa using valuation_additive_number_field_approximation_and_witt_vectors (weight_monotone_number_field_approximation_and_witt_vectors (by omega) h) h'
    have hsum := wit_add_coeff_vanishes bracket_scaled 0 (x' l - WittVector.map C (x l))
      (WittVector.map σ (n0_times_c0_cubed_bound l) - x' l) ha (fun j hj => weight_monotone_number_field_approximation_and_witt_vectors (by omega) (hδ l j hj)) j hj
    have e2 : WittVector.map σ (n0_times_c0_cubed_bound l) - WittVector.map C (x l) =
        (x' l - WittVector.map C (x l)) + (WittVector.map σ (n0_times_c0_cubed_bound l) - x' l) := by ring
    have h : weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + 1)
        ((x' l - WittVector.map C (x l)).coeff j - linear_combination_of_evaluations p m J (X ⟨(l, j), hj1⟩)) :=
      hx' ⟨(l, j), hj1⟩
    rw [e2]
    have g_inverse_lipschitz : ((x' l - WittVector.map C (x l)) + (WittVector.map σ (n0_times_c0_cubed_bound l) - x' l)).coeff j -
        linear_combination_of_evaluations p m J (X ⟨(l, j), hj1⟩) =
        ((((x' l - WittVector.map C (x l)) + (WittVector.map σ (n0_times_c0_cubed_bound l) - x' l)).coeff j -
          (x' l - WittVector.map C (x l)).coeff j - (WittVector.map σ (n0_times_c0_cubed_bound l) - x' l).coeff j) +
          ((x' l - WittVector.map C (x l)).coeff j - linear_combination_of_evaluations p m J (X ⟨(l, j), hj1⟩))) +
          (WittVector.map σ (n0_times_c0_cubed_bound l) - x' l).coeff j := by ring
    rw [g_inverse_lipschitz]
    exact valuation_additive_number_field_approximation_and_witt_vectors (valuation_additive_number_field_approximation_and_witt_vectors (by simpa using hsum) h) (weight_monotone_number_field_approximation_and_witt_vectors (by omega) (hδ l j hj))
  ·
    intro i hi
    have mv_poly_bounded : ((WittVector.map σ).comp (WittVector.map C)).comp
        (WittVector.map (C : Ω →+* main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1)) = WittVector.map C :=
      RingHom.ext fun (a : WittVector p Ω) => WittVector.ext fun n => by
        simp [WittVector.map_coeff, hσ]
    have complex_sign_to_zmod2 : eval₂ (WittVector.map C) (fun l => WittVector.map σ (n0_times_c0_cubed_bound l)) (ρ i) =
        WittVector.map σ (eval₂ (WittVector.map C) n0_times_c0_cubed_bound (galois_group_representation i)) := by
      rw [eval₂_comp_left, h_rho_bound_5]
      simp only
      rw [eval₂_map, mv_poly_bounded]
      rfl
    set Y := eval₂ (WittVector.map C) n0_times_c0_cubed_bound (galois_group_representation i) with h_y_def_4
    have h_eisenstein_data : eval x' (galois_group_representation i) = E i := by simp only [h_rho_bound_5, h_e_def_2]; rw [eval_map]
    have hcc : ∀ k, constantCoeff (G i k) = if k ∈ T then 0 else if i = k then 1 else 0 := by
      intro k
      have hD : ∀ l, constantCoeff ((eval x' (pderiv l (galois_group_representation i))).coeff 0) =
          (eval x (pderiv l (ρ i))).coeff 0 := by
        intro l
        simp only [h_rho_bound_5]
        rw [pderiv_map]
        exact eval_map_constant_coeff x x' hx0 _
      simp only [hG, hJ', map_sum, map_mul, constantCoeff_C, hD]
      by_cases hk : k ∈ T
      · simp [hk, h_le_submodule _ _ hk]
      · simpa [hk] using hM i hi k hk
    have hd : ∀ j (hj1 : j < m + 1), weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + (s + 1))
        ((E i).coeff j + (WittVector.map σ Y - E i).coeff j) := by
      intro j hj1
      have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      have h : weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + 1)
          ((Y - WittVector.map C (eval x' (galois_group_representation i))).coeff j - linear_combination_of_evaluations p m G (X ⟨(i, j), hj1⟩)) :=
        hY' ⟨(i, j), hj1⟩
      rw [h_eisenstein_data] at h
      have e1 : (WittVector.map σ Y - E i).coeff j =
          σ ((Y - WittVector.map C (E i)).coeff j - linear_combination_of_evaluations p m G (X ⟨(i, j), hj1⟩)) +
            σ (linear_combination_of_evaluations p m G (X ⟨(i, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, witt_vector_prop_2]
      have h_q_2 : ∀ k, G i k ^ p ^ j = C (constantCoeff (G i k)) ^ p ^ j +
          (G i k - C (constantCoeff (G i k))) ^ p ^ j := by
        intro k; rw [← add_pow_char_pow]; congr 1; ring
      have first_map_eq : ∑ k, C (constantCoeff (G i k)) ^ p ^ j * c ⟨(k, j), hj1⟩ =
          -(E i).coeff j := by
        rw [Finset.sum_eq_single i]
        · rw [hcc]; simp [hi, hc]
        · intro k _ hk
          rw [hcc]
          by_cases h_length_bound_4 : k ∈ T
          · simp [h_length_bound_4, hc]
          · simp [h_length_bound_4, Ne.symm hk, zero_pow hp0]
        · intro h'; exact absurd (Finset.mem_univ i) h'
      have h_second_in_k0 : weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + (s + 1))
          (∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩) := by
        refine weierstrass_congruence_sum _ _ fun k _ => ?_
        have hn : weighted_homogeneous_support_condition p m 1 (G i k - C (constantCoeff (G i k))) := weierstrass_divisibility_zero_const_coeff (by simp)
        obtain ⟨e, he⟩ : ∃ e, p ^ j = e + 1 :=
          ⟨p ^ j - 1, by have := Nat.pos_of_ne_zero hp0; omega⟩
        have house_pow_le_pow_house : weighted_homogeneous_support_condition p m 1 ((G i k - C (constantCoeff (G i k))) ^ p ^ j) := by
          rw [he, pow_succ]; exact weierstrass_divisibility_mul _ hn
        exact weight_monotone_number_field_approximation_and_witt_vectors (by omega) (weierstrass_congruence_mul house_pow_le_pow_house (decode_ne_c k j hj1))
      have g_inverse_lipschitz : ∑ k, G i k ^ p ^ j * c ⟨(k, j), hj1⟩ = -(E i).coeff j +
          ∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩ := by
        rw [← first_map_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [h_q_2, add_mul]
      rw [e1, automorphic_transfer_2, g_inverse_lipschitz]
      have hQ := weight_monotone_number_field_approximation_and_witt_vectors
        (show finsupp_p_weight p m j + (s + 1) ≤ finsupp_p_weight p m j + 1 + s by omega) (h_sigma_6 (by omega) h)
      convert valuation_additive_number_field_approximation_and_witt_vectors hQ h_second_in_k0 using 1
      ring
    intro j hj
    have hj1 : j < m + 1 := by omega
    have h_val_nonneg : ∀ j ≤ m, weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + s)
        ((WittVector.map σ Y - E i).coeff j) := fun j hj => by
      have := ideal_closed_under_subtraction (weight_monotone_number_field_approximation_and_witt_vectors (by omega) (hd j (by omega))) (h_k_exists_3 i hi j hj)
      simpa using this
    have h_apply := wit_add_coeff_vanishes bracket_scaled s (E i) (WittVector.map σ Y - E i) (h_k_exists_3 i hi) h_val_nonneg j hj
    rw [complex_sign_to_zmod2]
    have bounded_height_and_index_main_implication : WittVector.map σ Y = E i + (WittVector.map σ Y - E i) := by ring
    rw [bounded_height_and_index_main_implication]
    convert valuation_additive_number_field_approximation_and_witt_vectors (weight_monotone_number_field_approximation_and_witt_vectors (by omega) h_apply) (hd j hj1) using 1
    ring

end Step

theorem germ_matrix_rank_implies_partial_lifting : implication_to_number_field_approximation_and_witt_vectors_2 := by
  intro bracket_scaled p _ m t Ω ι κ _ _ _ _ T ρ x J hz jacobian_nondegenerate left_kernel_of_one_minus_eps
  classical
  have hD : ∀ i l, aeval (fun l => (x l).coeff 0)
      (pderiv l ((ρ i).map WittVector.constantCoeff)) = (eval x (pderiv l (ρ i))).coeff 0 := by
    intro i l
    rw [pderiv_map, coeff_zero_eval_power_series, aeval_def, eval₂_map, Algebra.algebraMap_self,
      RingHom.id_comp]
  obtain ⟨M, h_le_submodule, hM⟩ := matrix_inverse_extension T (fun i l => (eval x (pderiv l (ρ i))).coeff 0)
    fun v h_intro_88 boolean_component_weight => jacobian_nondegenerate.2 v h_intro_88 fun i hi => by simpa only [hD] using boolean_component_weight i hi
  have key : ∀ s, 1 ≤ s → ∃ x' : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1), diophantine_height_bounds p m x J x' ∧
      ∀ i ∉ T, ∀ j ≤ m, weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + s)
        ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact hensel_lemma_base_case bracket_scaled T ρ x J hz left_kernel_of_one_minus_eps
    | succ s hs ih =>
      obtain ⟨x', h1, h2⟩ := ih
      exact hensel_lemma_inductive_step bracket_scaled T ρ x J M h_le_submodule hM s hs x' h1 h2
  obtain ⟨x', h1, h2⟩ := key (t + 1) (by omega)
  exact ⟨x', h1, fun i hi j hj => weight_monotone_number_field_approximation_and_witt_vectors (by omega) (h2 i hi j hj)⟩

end bounded_height_framework.V.four_distinct_indices
