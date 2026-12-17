module
public import Proofs.witt_filtration_graded
public import Auxiliary.witt_vector_teichmuller

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_pole_structure.weighted_degree_filtration
open MvPolynomial valuation_weight_filtration

section Weight

variable {σ R : Type} [CommRing R] (w : σ → ℕ)

def weighted_degree_le_add_subgroup (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := by
    intro b hb
    simp at hb
  neg_mem' := by
    intro P hP b hb
    exact hP b (by rwa [support_neg] at hb)

theorem mem_weighted_degree_le_iff {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ weighted_degree_le_add_subgroup w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x := Iff.rfl

theorem constant_in_weight_zero_weighted_degree_filtration_2 (a : R) : C a ∈ weighted_degree_le_add_subgroup (σ := σ) w 0 := (mem_weighted_degree_le_iff w).2 fun b hb => by
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp

theorem variable_in_weight_of_var (v : σ) : (X v : MvPolynomial σ R) ∈ weighted_degree_le_add_subgroup w (w v) :=
  (mem_weighted_degree_le_iff w).2 fun b hb => by
    change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]

def weighted_degree_le_grading : step_function_structure_entropy_decomposition_determinant (MvPolynomial σ R) where
  F := weighted_degree_le_add_subgroup w
  one := C_1 (R := R) ▸ constant_in_weight_zero_weighted_degree_filtration_2 w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)

theorem monotone_weight_function : Monotone (weighted_degree_le_grading (R := R) w).F := fun _ _ hxy _ hP =>
  (mem_weighted_degree_le_iff w).2 fun b hb => ((mem_weighted_degree_le_iff w).1 hP b hb).trans hxy

theorem mem_filtration_iff {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ weighted_degree_le_add_subgroup w (N : ℤ) ↔ mv_polynomial_weight_bounded w N P := by
  simp only [mem_weighted_degree_le_iff, mv_polynomial_weight_bounded, Nat.cast_le]

theorem pow_preserves_graded_component {S : Type} [CommRing S] (Φ : step_function_structure_entropy_decomposition_determinant S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ]
    convert Φ.mul ih h using 2
    push_cast
    ring

theorem prod_in_filtration {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ weighted_degree_le_add_subgroup w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ weighted_degree_le_add_subgroup w' (Finsupp.weight w b) := by
  classical
  have key : ∀ t : Finset σ, (∏ v ∈ t, φ v ^ b v) ∈ weighted_degree_le_add_subgroup w' ((∑ v ∈ t, b v * w v : ℕ) : ℤ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero]
      exact (weighted_degree_le_grading w').one
    | insert v t boolean_component_weight ih =>
      rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight, Nat.cast_add]
      have h1 := pow_preserves_graded_component (weighted_degree_le_grading w') (hφ v) (b v)
      rw [← Nat.cast_mul] at h1
      exact (weighted_degree_le_grading w').mul h1 ih
  have hw : Finsupp.weight w b = ∑ v ∈ b.support, b v * w v := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact key b.support

theorem aeval_preserves_filtration_weighted_degree_filtration_2 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ weighted_degree_le_add_subgroup w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ weighted_degree_le_add_subgroup w x) :
    aeval φ Q ∈ weighted_degree_le_add_subgroup w' x := by
  classical
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (weighted_degree_le_grading w').mul (constant_in_weight_zero_weighted_degree_filtration_2 w' (Q.coeff b)) (prod_in_filtration w w' φ hφ b)
  rw [zero_add] at h
  exact monotone_weight_function w' ((mem_weighted_degree_le_iff w).1 hQ b hb) h

end Weight

variable (p : ℕ) [Fact p.Prime]

theorem witt_vector_map_commutes_weighted_degree_filtration_2_2 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ} (x₀ : A) (y : Fin m → A) :
    WittVector.map g (one_point_coords p x₀ y) = one_point_coords p (g x₀) (fun j => g (y j)) := by
  ext j
  rw [WittVector.map_coeff]
  rcases j with _ | j
  · simp [one_point_coords]
  · simp only [one_point_coords, WittVector.coeff_mk]
    split_ifs <;> simp

def witt_cross_term_weighted_degree_filtration_2 {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector p A :=
  one_point_coords p 1 (fun j => y (i₀, j)) ^ n * (if i = i₀ then 1 else one_point_coords p 1 fun j => y (i, j))

theorem witt_cross_term_map_weighted_degree_filtration_2 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (witt_cross_term_weighted_degree_filtration_2 p y n i₀ i) = witt_cross_term_weighted_degree_filtration_2 p (fun v => g (y v)) n i₀ i := by
  unfold witt_cross_term_weighted_degree_filtration_2
  split_ifs <;> simp [witt_vector_map_commutes_weighted_degree_filtration_2_2]

def filtration_coefficient_map (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) (v : Fin s × Fin m) :
    mv_poly_ring_witt_verschiebung_filtration R s m :=
  (witt_cross_term_weighted_degree_filtration_2 p (X : Fin s × Fin m → mv_poly_ring_witt_verschiebung_filtration R s m) (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)

theorem filtration_map_eq_aeval (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ = aeval (filtration_coefficient_map p R m e i₀) :=
  rfl

theorem witt_vector_coefficient_identity_weighted_degree_filtration_2 {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    coeff_in_filter_shifted (weighted_degree_le_grading (R := R) (degree_weight_witt_verschiebung_filtration p (s := s) (m := m))) 0 m (one_point_coords p (A := mv_poly_ring_witt_verschiebung_filtration R s m) 1 fun j => X (i, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [one_point_coords] using (weighted_degree_le_grading (R := R) (degree_weight_witt_verschiebung_filtration p (s := s) (m := m))).one
  · simp only [one_point_coords, WittVector.coeff_mk]
    split_ifs with h
    · refine monotone_weight_function _ (le_of_eq ?_) (variable_in_weight_of_var (R := R) (degree_weight_witt_verschiebung_filtration p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [degree_weight_witt_verschiebung_filtration]
      push_cast
      ring
    · exact zero_mem _

theorem coeff_in_filtration_level {R : Type} [CommRing R] {s m : ℕ} [CharP (mv_poly_ring_witt_verschiebung_filtration R s m) p] (n : ℕ) (i₀ : Fin s)
    (v : Fin s × Fin m) :
    (witt_cross_term_weighted_degree_filtration_2 p (X : Fin s × Fin m → mv_poly_ring_witt_verschiebung_filtration R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      weighted_degree_le_add_subgroup (degree_weight_witt_verschiebung_filtration p) (degree_weight_witt_verschiebung_filtration p v : ℤ) := by
  have hm := monotone_weight_function (R := R) (degree_weight_witt_verschiebung_filtration p (s := s) (m := m))
  have h1 : coeff_in_filter_shifted (weighted_degree_le_grading (R := R) (degree_weight_witt_verschiebung_filtration p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else one_point_coords p (A := mv_poly_ring_witt_verschiebung_filtration R s m) 1 fun j => X (v.1, j)) := by
    split_ifs
    · exact coeff_in_filter_scaled.toR hm coeff_in_filter_scaled.multiset_nil
    · exact witt_vector_coefficient_identity_weighted_degree_filtration_2 p v.1
  have h : coeff_in_filter_shifted (weighted_degree_le_grading (R := R) (degree_weight_witt_verschiebung_filtration p (s := s) (m := m))) 0 m
      (witt_cross_term_weighted_degree_filtration_2 p (X : Fin s × Fin m → mv_poly_ring_witt_verschiebung_filtration R s m) n i₀ v.1) := by
    unfold witt_cross_term_weighted_degree_filtration_2
    simpa only [add_zero] using coeff_in_filter_shifted.mul hm (coeff_in_filter_shifted.pow hm (witt_vector_coefficient_identity_weighted_degree_filtration_2 p i₀) n) h1
  have boolean_component_weight := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [degree_weight_witt_verschiebung_filtration]
  push_cast
  ring

variable (K : Type) [Field K] [CharP K p]

theorem filtration_map_preserves_level {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : mv_poly_ring_witt_verschiebung_filtration R s m) (N : ℕ) (hQ : mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) N Q) : mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) N (frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ Q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (mv_poly_ring_witt_verschiebung_filtration R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (mv_poly_ring_witt_verschiebung_filtration R s m)).injective p
    rw [← mem_filtration_iff] at hQ ⊢
    rw [filtration_map_eq_aeval]
    exact aeval_preserves_filtration_weighted_degree_filtration_2 _ _ _ (fun v => coeff_in_filtration_level p _ i₀ v) hQ

theorem coeff_in_submodule_weighted_degree_filtration_2 {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : mv_poly_ring_witt_verschiebung_filtration R s m) (V : Submodule K R) (hQ : ∀ b, Q.coeff b ∈ V) (b : Fin s × Fin m →₀ ℕ) :
    (frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ Q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      filtration_coefficient_map p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range := fun v =>
    RingHom.mem_range.2 ⟨filtration_coefficient_map p K m e i₀ v, by
      unfold filtration_coefficient_map
      rw [← WittVector.map_coeff, witt_cross_term_map_weighted_degree_filtration_2]
      simp [map_X]⟩
  rw [filtration_map_eq_aeval, Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
  have H_product_rule : (c.prod fun v k => filtration_coefficient_map p R m e i₀ v ^ k) ∈
      (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, filtration_coefficient_map p R m e i₀ v ^ c v) ∈ _)
  obtain ⟨P, hP⟩ := RingHom.mem_range.1 H_product_rule
  rw [← hP, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ (hQ c)

theorem eval2_filtration_map_formula {s m : ℕ} {R : Type} [CommRing R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : mv_poly_ring_witt_verschiebung_filtration R s m)
    {A : Type} [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A) :
    eval₂ f v' (frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ Q) =
      eval₂ f (fun v => (witt_cross_term_weighted_degree_filtration_2 p v' (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)) Q := by
  have hk : (eval₂Hom f v').comp (algebraMap R (mv_poly_ring_witt_verschiebung_filtration R s m)) = f := RingHom.ext fun r => by simp
  show eval₂Hom f v' (frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ Q) = _
  rw [filtration_map_eq_aeval, aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, filtration_coefficient_map]
  rw [← WittVector.map_coeff, witt_cross_term_map_weighted_degree_filtration_2]
  simp

end bounded_height_framework.height_bound_implications.bounded_pole_structure.weighted_degree_filtration

open bounded_height_framework.height_bound_implications.bounded_pole_structure.weighted_degree_filtration in
theorem bounded_height_framework.height_bound_implications.bounded_pole_structure.multiply_by_X_s_aeval : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    bounded_height_framework.height_bound_implications.bounded_pole_structure.variable_substitution_properties p K := by
  intro p _ K _ _ s m R _ _ e i₀ Q
  exact ⟨fun N hN => filtration_map_preserves_level p K e i₀ Q N hN, fun V hV b => coeff_in_submodule_weighted_degree_filtration_2 p K e i₀ Q V hV b,
    fun A _ f v' => eval2_filtration_map_formula p e i₀ Q f v'⟩
