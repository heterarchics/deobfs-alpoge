import Proofs.jacobian_witt_relations
import Proofs.witt_vector_frobenius

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_closure

open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section uniform_height_bound_statement_main_conjecture_and_valuation_fra

variable (p : ℕ) [Fact p.Prime]

private abbrev witt_index_pair_number_field_height_closure (s m : ℕ) := Option (Fin s) × Fin m

private def witt_weight_with_succ {s m : ℕ} (v : witt_index_pair_number_field_height_closure s m) : ℕ :=
  ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)

private def witt_weight_simple {s m : ℕ} (v : witt_index_pair_number_field_height_closure s m) : ℕ := p ^ ((v.2 : ℕ) + 1)

private def witt_vector_from_y_number_field_height_closure {A : Type} [CommRing A] {s m : ℕ} (y : witt_index_pair_number_field_height_closure s m → A) (n : ℕ)
    (i : Fin s) : WittVector p A :=
  witt_vector_from_head_and_tail p 1 (fun j => y (none, j)) ^ n * witt_vector_from_head_and_tail p 1 (fun j => y (some i, j))

private def mv_poly_coeff_extraction (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (witt_index_pair_number_field_height_closure s m) R :=
  (witt_vector_from_y_number_field_height_closure p (X : witt_index_pair_number_field_height_closure s m → MvPolynomial (witt_index_pair_number_field_height_closure s m) R)
    (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff ((v.2 : ℕ) + 1)

private def witt_variable_mapping (R : Type) [CommRing R] {s m : ℕ} :
    witt_index_pair_number_field_height_closure s m → MvPolynomial (index_type_number_field_height_closure s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

private def witt_coefficient_combination {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (a : A) (c : Fin s → A) : witt_index_pair_number_field_height_closure s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)

private def witt_polynomial_evaluation (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ)
    (q : mv_polynomial_indexed R s m) : MvPolynomial (index_type_number_field_height_closure s m) R :=
  ∑ b ∈ (aeval (mv_poly_coeff_extraction p R e) q).support, C ((aeval (mv_poly_coeff_extraction p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (witt_weight_simple p) b) *
      ∏ v ∈ b.support, witt_variable_mapping p R v ^ b v

omit [Fact p.Prime] in
private theorem trunc_witt_coeff_zero {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) :
    (witt_vector_from_head_and_tail p x₀ y).coeff 0 = x₀ := by
  simp [witt_vector_from_head_and_tail]

omit [Fact p.Prime] in
private theorem trunc_witt_coeff_succ {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ}
    (h : j < m) : (witt_vector_from_head_and_tail p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [witt_vector_from_head_and_tail, h]

private theorem witt_pow_coeff_zero {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) :
    (x ^ n).coeff 0 = x.coeff 0 ^ n := by
  simp only [← WittVector.constantCoeff_apply, map_pow]

private theorem witt_map_commutes_number_field_height_closure {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : witt_index_pair_number_field_height_closure s m → A) (n : ℕ) (i : Fin s) :
    WittVector.map g (witt_vector_from_y_number_field_height_closure p y n i) = witt_vector_from_y_number_field_height_closure p (fun v => g (y v)) n i := by
  simp [witt_vector_from_y_number_field_height_closure, substitution_coefficient_estimates.witt_vector_map_commutes_with_construction]

omit [Fact p.Prime] in
private theorem frobenius_coefficient_property {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    coeff_in_filter_shifted (valuation_from_weight (R := R) (witt_weight_with_succ p (s := s) (m := m))) 0 m
      (witt_vector_from_head_and_tail p (A := MvPolynomial (witt_index_pair_number_field_height_closure s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [witt_vector_from_head_and_tail] using (valuation_from_weight (R := R) (witt_weight_with_succ p (s := s) (m := m))).one
  · simp only [witt_vector_from_head_and_tail, WittVector.coeff_mk]
    split_ifs with h
    · refine valuation_monotone_multivariate_polynomial_homogeneous _ (le_of_eq ?_) (variable_in_weight_bound (R := R) (witt_weight_with_succ p) (c, ⟨j,
        h⟩))
      simp only [witt_weight_with_succ]
      push_cast
      ring
    · exact zero_mem _

private theorem witt_vector_coefficient_membership_number_field_height_closure {R : Type} [CommRing R] {s m : ℕ}
    [CharP (MvPolynomial (witt_index_pair_number_field_height_closure s m) R) p] (e : Fin s → ℤ) (v : Fin s × Fin m) :
    mv_poly_coeff_extraction p R e v ∈ weighted_degree_subgroup (witt_weight_with_succ p) (secondary_exponent p v : ℤ) := by
  have hm := valuation_monotone_multivariate_polynomial_homogeneous (R := R) (witt_weight_with_succ p (s := s) (m := m))
  have h : coeff_in_filter_shifted (valuation_from_weight (R := R) (witt_weight_with_succ p (s := s) (m := m))) 0 m
      (witt_vector_from_y_number_field_height_closure p (X : witt_index_pair_number_field_height_closure s m → MvPolynomial (witt_index_pair_number_field_height_closure s m) R)
        (e v.1 % (p : ℤ) ^ m).toNat v.1) := by
    simpa only [witt_vector_from_y_number_field_height_closure, add_zero] using
      coeff_in_filter_shifted.mul hm (coeff_in_filter_shifted.pow hm (frobenius_coefficient_property p none) _) (frobenius_coefficient_property p (some v.1))
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [secondary_exponent]
  push_cast
  ring

private theorem aeval_preserves_weight_bound_number_field_height_closure (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R]
    [Algebra K R] {s m W : ℕ} (e : Fin s → ℤ) (q : mv_polynomial_indexed R s m)
    (hq : mv_polynomial_weight_bounded (secondary_exponent p) W q) : mv_polynomial_weight_bounded (witt_weight_with_succ p) W (aeval (mv_poly_coeff_extraction p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · have : CharP (MvPolynomial (witt_index_pair_number_field_height_closure s m) R) p :=
      charP_of_injective_algebraMap
        (algebraMap K (MvPolynomial (witt_index_pair_number_field_height_closure s m) R)).injective p
    rw [← nat_weight_membership_equiv] at hq ⊢
    exact aeval_preserves_weight_bound_multivariate_polynomial_homogeneous _ _ _ (fun v => witt_vector_coefficient_membership_number_field_height_closure p e v) hq

omit [Fact p.Prime] in
private theorem weight_inequality_finsupp {s m : ℕ} (b : witt_index_pair_number_field_height_closure s m →₀ ℕ) :
    Finsupp.weight (witt_weight_simple p) b ≤ Finsupp.weight (witt_weight_with_succ p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, witt_weight_simple, witt_weight_with_succ]
  exact Finset.sum_le_sum fun v _ =>
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem coeff_C_mul_in_submodule {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (V : Submodule K R) {r : R} (hr : r ∈ V)
    {P : MvPolynomial σ R} (hP : P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr

private theorem aeval_coeff_in_submodule_number_field_height_closure {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {s m : ℕ} (e : Fin s → ℤ) (q : mv_polynomial_indexed R s m) (V : Submodule K R)
    (hq : ∀ b, q.coeff b ∈ V) (b : witt_index_pair_number_field_height_closure s m →₀ ℕ) :
    (aeval (mv_poly_coeff_extraction p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      mv_poly_coeff_extraction p R e v ∈ (MvPolynomial.map (σ := witt_index_pair_number_field_height_closure s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨mv_poly_coeff_extraction p K e v, by
      rw [mv_poly_coeff_extraction, mv_poly_coeff_extraction, ← WittVector.map_coeff, witt_map_commutes_number_field_height_closure]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  exact coeff_C_mul_in_submodule V (hq c) (prod_mem fun v _ => pow_mem (hφ v) _) b

omit [Fact p.Prime] in
private theorem witt_vector_coefficient_bound_number_field_height_closure {R : Type} [CommRing R] {s m : ℕ} (v : witt_index_pair_number_field_height_closure s m) :
    witt_variable_mapping p R v ∈ weighted_degree_subgroup (power_weight_function p) ((2 * witt_weight_simple p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine valuation_monotone_multivariate_polynomial_homogeneous _ (Nat.cast_le.2 ?_)
      (variable_in_weight_bound (R := R) (power_weight_function p) (Sum.inl (none, j.succ)))
    simp only [power_weight_function, witt_weight_simple, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (valuation_from_weight (R := R) (power_weight_function p (s := s) (m := m))).mul
      (multivariate_polynomial_homogeneous.valuation_power_mul_multivariate_polynomial_homogeneous (valuation_from_weight (R := R) (power_weight_function p (s := s) (m := m)))
        (variable_in_weight_bound (R := R) (power_weight_function p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (variable_in_weight_bound (R := R) (power_weight_function p) (Sum.inl (some i, j.succ)))
    refine valuation_monotone_multivariate_polynomial_homogeneous _ (le_of_eq ?_) h
    simp only [power_weight_function, witt_weight_simple, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring

private theorem weight_bound_under_polynomial_map (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R]
    [Algebra K R] {s m W : ℕ} (e : Fin s → ℤ) (q : mv_polynomial_indexed R s m)
    (hq : mv_polynomial_weight_bounded (secondary_exponent p) W q) : mv_polynomial_weight_bounded (power_weight_function p) (2 * W) (witt_polynomial_evaluation p R W e q) := by
  classical
  rw [← nat_weight_membership_equiv]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (witt_weight_simple p) b ≤ W :=
    (weight_inequality_finsupp p b).trans (aeval_preserves_weight_bound_number_field_height_closure p K e q hq b hb)
  have hG := product_in_weight_bound (fun v => 2 * witt_weight_simple p v) (power_weight_function p) (witt_variable_mapping p R)
    (witt_vector_coefficient_bound_number_field_height_closure p) b
  rw [Finsupp.prod] at hG
  have h := (valuation_from_weight (power_weight_function p)).mul ((valuation_from_weight (power_weight_function p)).mul
    (constant_in_weight_zero_multivariate_polynomial_homogeneous (power_weight_function p) ((aeval (mv_poly_coeff_extraction p R e) q).coeff b))
    (multivariate_polynomial_homogeneous.valuation_power_mul_multivariate_polynomial_homogeneous (valuation_from_weight (power_weight_function p))
      (variable_in_weight_bound (R := R) (power_weight_function p) (Sum.inl (none, 0) : index_type_number_field_height_closure s m))
      (W - Finsupp.weight (witt_weight_simple p) b))) hG
  refine valuation_monotone_multivariate_polynomial_homogeneous (power_weight_function p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * witt_weight_simple p v) b =
      2 * Finsupp.weight (witt_weight_simple p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : power_weight_function p (Sum.inl (none, 0) : index_type_number_field_height_closure s m) = 1 := by simp [power_weight_function]
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  have h_weight_le_w : (Finsupp.weight (witt_weight_simple p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  linarith

private theorem witt_vector_coeff_submodule_membership {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : mv_polynomial_indexed R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V)
    (a : index_type_number_field_height_closure s m →₀ ℕ) : (witt_polynomial_evaluation p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : index_type_number_field_height_closure s m, (X v : MvPolynomial (index_type_number_field_height_closure s m) R) ∈
      (MvPolynomial.map (σ := index_type_number_field_height_closure s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : witt_index_pair_number_field_height_closure s m,
      witt_variable_mapping p R v ∈ (MvPolynomial.map (σ := index_type_number_field_height_closure s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · exact hX _
    · exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [witt_polynomial_evaluation, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact coeff_C_mul_in_submodule V (aeval_coeff_in_submodule_number_field_height_closure p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a

private theorem eval2_aeval_communication {R A : Type} [CommRing R] [CommRing A] {s m : ℕ}
    (e : Fin s → ℤ) (q : mv_polynomial_indexed R s m) (f : R →+* A) (y : witt_index_pair_number_field_height_closure s m → A) :
    eval₂ f y (aeval (mv_poly_coeff_extraction p R e) q) = eval₂ f (fun v =>
      (witt_vector_from_y_number_field_height_closure p y (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (witt_index_pair_number_field_height_closure s m) R)) = f :=
    RingHom.ext fun r => by simp
  change eval₂Hom f y (aeval (mv_poly_coeff_extraction p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, mv_poly_coeff_extraction]
  rw [← WittVector.map_coeff, witt_map_commutes_number_field_height_closure]
  simp

private theorem unit_power_cancellation_number_field_height_closure {A : Type} [CommRing A] {x₀ x' u₀ h_u_var a t : A} {k₁ k₂ : ℕ}
    (hx : x₀ * x' = 1) (ha : u₀ * a = 1) (ht : t * h_u_var = u₀ ^ 1)
    (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * h_u_var) : x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux

private theorem teichmuller_truncate_identity {A : Type} [CommRing A] {m : ℕ} (w : WittVector p A)
    (c : A) (y : Fin m → A) (hc : c * w.coeff 0 = 1)
    (hy : ∀ j : Fin m, y j = c ^ p ^ ((j : ℕ) + 1) * w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (witt_vector_from_head_and_tail p 1 y) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p c * w) := by
  rw [valuation_weight_filtration.witt_truncate_eq_iff]
  intro j hj
  rw [valuation_weight_filtration.teichmuller_times_witt_coeff]
  rcases j with _ | j
  · rw [trunc_witt_coeff_zero, pow_zero, pow_one, hc]
  · rw [trunc_witt_coeff_succ p _ _ (by omega : j < m), hy]

private theorem witt_vector_coefficient_formula_number_field_height_closure {A : Type} [CommRing A] [CharP A p]
    (scalar_point_eq_zero : teichmuller_coefficient_identity_number_field_height_closure_3 p) {s m : ℕ} (e : Fin s → ℤ) (x u' : Fin s → WittVector p A)
    (u : WittVector p A) (x' t : Fin s → A) (a : A) (hx : ∀ i, (x i).coeff 0 * x' i = 1)
    (ha : u.coeff 0 * a = 1) (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (witt_vector_from_y_number_field_height_closure p (witt_coefficient_combination p (m := m) u u' a fun i => t i * a)
      (e i % (p : ℤ) ^ m).toNat i).coeff n = x' i ^ p ^ n * (x i).coeff n := by
  have pred_trace : WittVector.truncate (m + 1)
      (witt_vector_from_y_number_field_height_closure p (witt_coefficient_combination p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [witt_vector_from_y_number_field_height_closure, map_mul, map_pow,
      teichmuller_truncate_identity p u a (fun j => witt_coefficient_combination p u u' a (fun i => t i * a) (none, j))
        (by rw [mul_comm, ha]) fun _ => rfl,
      teichmuller_truncate_identity p (u' i) (t i * a)
        (fun j => witt_coefficient_combination p u u' a (fun i => t i * a) (some i, j))
        (by linear_combination a * ht i + ha) fun _ => rfl, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat =
      u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, witt_pow_coeff_zero, witt_pow_coeff_zero] at h
  rw [valuation_weight_filtration.witt_truncate_eq_iff.1 pred_trace n hn, ← unit_power_cancellation_number_field_height_closure (hx i) ha (ht i) h0,
    ← scalar_point_eq_zero A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn, valuation_weight_filtration.teichmuller_times_witt_coeff]

omit [Fact p.Prime] in
private theorem eval2_witt_vector_power_identity {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ}
    (u : WittVector p A) (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A)
    (ha : u.coeff 0 * a = 1) (v : witt_index_pair_number_field_height_closure s m) :
    eval_sum_elim_witt_vectors p (m := m) u u' t (Sum.inl (none, 0)) ^ witt_weight_simple p v *
        witt_coefficient_combination p u u' a (fun i => t i * a) v =
      eval₂ f (eval_sum_elim_witt_vectors p u u' t) (witt_variable_mapping p R v) := by
  have h (k : ℕ) : (u.coeff 0 * a) ^ k = 1 := by rw [ha, one_pow]
  obtain ⟨_ | i, j⟩ := v
  · simp only [witt_variable_mapping, witt_coefficient_combination, witt_weight_simple, eval₂_X, eval_sum_elim_witt_vectors, Sum.elim_inl,
      Option.elim_none, Fin.val_zero, Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h (p ^ ((j : ℕ) + 1))
  · simp only [witt_variable_mapping, witt_coefficient_combination, witt_weight_simple, eval₂_mul, eval₂_pow, eval₂_X, eval_sum_elim_witt_vectors,
      Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h (p ^ ((j : ℕ) + 1))

end uniform_height_bound_statement_main_conjecture_and_valuation_fra

theorem main_result_number_field_height_closure_2 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    general_case_implication p K := by
  intro p _ K _ _ scalar_point_eq_zero h_ring_hypothesis R _ _ s m W V q hV hW e
  refine ⟨witt_polynomial_evaluation p R W e q, witt_vector_coeff_submodule_membership p e q V hV, weight_bound_under_polynomial_map p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have key := h_ring_hypothesis R A (witt_index_pair_number_field_height_closure s m) (index_type_number_field_height_closure s m) f.toRingHom (witt_weight_simple p) W
    (aeval (mv_poly_coeff_extraction p R e) q) (witt_coefficient_combination p u u' a fun i => t i * a) (witt_variable_mapping p R)
    (eval_sum_elim_witt_vectors p u u' t) (Sum.inl (none, 0))
    (fun b hb => (weight_inequality_finsupp p b).trans (aeval_preserves_weight_bound_number_field_height_closure p K e q hW b hb))
    (eval2_witt_vector_power_identity p f.toRingHom u u' t a ha)
  refine Eq.trans ?_ key
  rw [eval2_aeval_communication]
  congr 2
  funext v
  rw [witt_vector_coefficient_formula_number_field_height_closure p scalar_point_eq_zero e x u' u x' t a hx ha ht hrel v.1 v.2.isLt, mul_comm]

end multivariate_polynomial_homogeneous.number_field_height_closure
