import Proofs.witt_congruence_induction
import Proofs.weighted_counting_bounds

section

noncomputable section
namespace bounded_height_framework.height_bound_implications.subalgebra_extension_existence.witt_frobenius_coefficients
open MvPolynomial valuation_weight_filtration bounded_height_framework.height_bound_implications.bounded_pole_structure bounded_height_framework.height_bound_implications.bounded_pole_structure.weighted_degree_filtration

variable (p : ℕ) [Fact p.Prime]

abbrev option_fin_prod (s m : ℕ) := Option (Fin s) × Fin m

def bound_fn {s m : ℕ} (v : option_fin_prod s m) : ℕ := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)

def power_bound_fn {s m : ℕ} (v : option_fin_prod s m) : ℕ := p ^ ((v.2 : ℕ) + 1)

def witt_vector_from_y_witt_frobenius_coefficients {A : Type} [CommRing A] {s m : ℕ} (y : option_fin_prod s m → A) (n : ℕ) (i : Fin s) :
    WittVector p A :=
  one_point_coords p 1 (fun j => y (none, j)) ^ n * one_point_coords p 1 (fun j => y (some i, j))

def witt_polynomial_coefficient_extraction (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (option_fin_prod s m) R :=
  (witt_vector_from_y_witt_frobenius_coefficients p (X : option_fin_prod s m → MvPolynomial (option_fin_prod s m) R)
      (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
    ((v.2 : ℕ) + 1)

def witt_poly_var_map (R : Type) [CommRing R] {s m : ℕ} : option_fin_prod s m → MvPolynomial (index_type_witt_coefficient_bounds s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

def witt_vector_scalar_function {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (a : A)
    (c : Fin s → A) : option_fin_prod s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)

def witt_polynomial_weighted_sum (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ) (q : mv_poly_ring_witt_verschiebung_filtration R s m) :
    MvPolynomial (index_type_witt_coefficient_bounds s m) R :=
  ∑ b ∈ (aeval (witt_polynomial_coefficient_extraction p R e) q).support, C ((aeval (witt_polynomial_coefficient_extraction p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (power_bound_fn p) b) * ∏ v ∈ b.support,
        witt_poly_var_map p R v ^ b v

theorem witt_vector_zeroth_coeff {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) :
    (one_point_coords p x₀ y).coeff 0 = x₀ := by
  simp [one_point_coords]

theorem witt_vector_jth_coeff {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ}
    (h : j < m) :
    (one_point_coords p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [one_point_coords, h]

theorem witt_vector_pow_zeroth_coeff {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) : (x ^ n).coeff 0 =
    x.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem witt_vector_map_commutes_witt_frobenius_coefficients_3 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : option_fin_prod s m → A)
    (n : ℕ) (i : Fin s) : WittVector.map g (witt_vector_from_y_witt_frobenius_coefficients p y n i) =
        witt_vector_from_y_witt_frobenius_coefficients p (fun v => g (y v)) n i := by
  simp [witt_vector_from_y_witt_frobenius_coefficients, witt_vector_map_commutes_weighted_degree_filtration_2_3]

theorem witt_frobenius_coefficient_identity {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    coeff_in_filter_shifted (valuation_ideal_filter (R := R) (bound_fn p (s := s) (m := m))) 0 m
      (one_point_coords p (A := MvPolynomial (option_fin_prod s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [one_point_coords] using (valuation_ideal_filter (R := R) (bound_fn p (s := s) (m := m))).one
  · simp only [one_point_coords, WittVector.coeff_mk]
    split_ifs with h
    · refine monotone_weight_function _ (le_of_eq ?_)
          (variable_in_weight_of_var (R := R) (bound_fn p (s := s) (m := m)) (c, ⟨j, h⟩))
      simp only [bound_fn]
      push_cast
      ring
    · exact zero_mem _

theorem teichmuller_coefficient_divisibility {R : Type} [CommRing R] {s m : ℕ} [CharP (MvPolynomial (option_fin_prod s m) R) p]
    (e : Fin s → ℤ) (v : Fin s × Fin m) : witt_polynomial_coefficient_extraction p R e v ∈ weighted_degree_le_add_subgroup (bound_fn p) (degree_weight_witt_verschiebung_filtration p v : ℤ) := by
  have hm := monotone_weight_function (R := R) (bound_fn p (s := s) (m := m))
  have h : coeff_in_filter_shifted (valuation_ideal_filter (R := R) (bound_fn p (s := s) (m := m))) 0 m
      (witt_vector_from_y_witt_frobenius_coefficients p (X : option_fin_prod s m → MvPolynomial (option_fin_prod s m) R)
          (e v.1 % (p : ℤ) ^ m).toNat v.1) := by
    unfold witt_vector_from_y_witt_frobenius_coefficients
    simpa only [add_zero] using
      coeff_in_filter_shifted.mul hm (coeff_in_filter_shifted.pow hm (witt_frobenius_coefficient_identity p none) _) (witt_frobenius_coefficient_identity p (some v.1))
  have boolean_component_weight := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [degree_weight_witt_verschiebung_filtration]
  push_cast
  ring

theorem aeval_preserves_weight_bound_witt_frobenius_coefficients (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : mv_poly_ring_witt_verschiebung_filtration R s m) (hq : mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) W q) :
        mv_polynomial_weight_bounded (bound_fn p) W (aeval (witt_polynomial_coefficient_extraction p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (MvPolynomial (option_fin_prod s m) R) p :=
      charP_of_injective_algebraMap (algebraMap K (MvPolynomial (option_fin_prod s m) R)).injective p
    rw [← mem_filtration_iff] at hq ⊢
    exact aeval_preserves_filtration_weighted_degree_filtration_2 _ _ _ (fun v => teichmuller_coefficient_divisibility p e v) hq

theorem finsupp_weight_inequality {s m : ℕ} (b : option_fin_prod s m →₀ ℕ) :
    Finsupp.weight (power_bound_fn p) b ≤ Finsupp.weight (bound_fn p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, power_bound_fn, bound_fn]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem coeff_mul_constant_in_submodule {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (V : Submodule K R) {r : R}
    (hr : r ∈ V) {P : MvPolynomial σ R} (hP :
        P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr

theorem aeval_coeff_in_submodule_witt_frobenius_coefficients {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ} (e : Fin s → ℤ)
    (q : mv_poly_ring_witt_verschiebung_filtration R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (b : option_fin_prod s m →₀ ℕ) :
    (aeval (witt_polynomial_coefficient_extraction p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      witt_polynomial_coefficient_extraction p R e v ∈ (MvPolynomial.map (σ := option_fin_prod s m) (algebraMap K R)).range := fun v =>
    RingHom.mem_range.2 ⟨witt_polynomial_coefficient_extraction p K e v, by
      unfold witt_polynomial_coefficient_extraction
      rw [← WittVector.map_coeff, witt_vector_map_commutes_witt_frobenius_coefficients_3]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  have H_product_rule : (c.prod fun v k => witt_polynomial_coefficient_extraction p R e v ^ k) ∈
      (MvPolynomial.map (σ := option_fin_prod s m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, witt_polynomial_coefficient_extraction p R e v ^ c v) ∈ _)
  exact coeff_mul_constant_in_submodule V (hq c) H_product_rule b

theorem witt_coefficient_divisibility_alt {R : Type} [CommRing R] {s m : ℕ} (v : option_fin_prod s m) :
    witt_poly_var_map p R v ∈ weighted_degree_le_add_subgroup (index_to_nat_witt_coefficient_bounds p) ((2 * power_bound_fn p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine monotone_weight_function _ (Nat.cast_le.2 ?_)
        (variable_in_weight_of_var (R := R) (index_to_nat_witt_coefficient_bounds p) (Sum.inl (none, j.succ)))
    simp only [index_to_nat_witt_coefficient_bounds, power_bound_fn, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (valuation_ideal_filter (R := R) (index_to_nat_witt_coefficient_bounds p (s := s) (m := m))).mul
      (power_preserves_graded_component (valuation_ideal_filter (R := R) (index_to_nat_witt_coefficient_bounds p (s := s) (m := m)))
        (variable_in_weight_of_var (R := R) (index_to_nat_witt_coefficient_bounds p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (variable_in_weight_of_var (R := R) (index_to_nat_witt_coefficient_bounds p) (Sum.inl (some i, j.succ)))
    refine monotone_weight_function _ (le_of_eq ?_) h
    simp only [index_to_nat_witt_coefficient_bounds, power_bound_fn, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring

theorem witt_poly_weight_bound (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R]
    {s m W : ℕ}
    (e : Fin s → ℤ) (q : mv_poly_ring_witt_verschiebung_filtration R s m) (hq : mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) W q) :
        mv_polynomial_weight_bounded (index_to_nat_witt_coefficient_bounds p) (2 * W) (witt_polynomial_weighted_sum p R W e q) := by
  classical
  have hq'' := aeval_preserves_weight_bound_witt_frobenius_coefficients p K e q hq
  rw [← mem_filtration_iff]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (power_bound_fn p) b ≤ W := (finsupp_weight_inequality p b).trans (hq'' b hb)
  have hG := prod_in_filtration (fun v => 2 * power_bound_fn p v) (index_to_nat_witt_coefficient_bounds p) (witt_poly_var_map p R)
      (witt_coefficient_divisibility_alt p) b
  rw [Finsupp.prod] at hG
  have h := (valuation_ideal_filter (index_to_nat_witt_coefficient_bounds p)).mul ((valuation_ideal_filter (index_to_nat_witt_coefficient_bounds p)).mul
    (constant_in_weight_zero_weighted_degree_filtration_2 (index_to_nat_witt_coefficient_bounds p) ((aeval (witt_polynomial_coefficient_extraction p R e) q).coeff b))
    (power_preserves_graded_component (valuation_ideal_filter (index_to_nat_witt_coefficient_bounds p))
        (variable_in_weight_of_var (R := R) (index_to_nat_witt_coefficient_bounds p) (Sum.inl (none, 0) : index_type_witt_coefficient_bounds s m))
      (W - Finsupp.weight (power_bound_fn p) b))) hG
  refine monotone_weight_function (index_to_nat_witt_coefficient_bounds p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * power_bound_fn p v) b = 2 * Finsupp.weight (power_bound_fn p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : index_to_nat_witt_coefficient_bounds p (Sum.inl (none, 0) : index_type_witt_coefficient_bounds s m) = 1 := by simp [index_to_nat_witt_coefficient_bounds]
  have h_weight_le_w : (Finsupp.weight (power_bound_fn p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  linarith

theorem witt_poly_coefficients_in_submodule {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ)
    (q : mv_poly_ring_witt_verschiebung_filtration R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (a : index_type_witt_coefficient_bounds s m →₀ ℕ) :
    (witt_polynomial_weighted_sum p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : index_type_witt_coefficient_bounds s m,
      (X v : MvPolynomial (index_type_witt_coefficient_bounds s m) R) ∈
          (MvPolynomial.map (σ := index_type_witt_coefficient_bounds s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : option_fin_prod s m,
      witt_poly_var_map p R v ∈ (MvPolynomial.map (σ := index_type_witt_coefficient_bounds s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · simp only [witt_poly_var_map]
      exact hX _
    · simp only [witt_poly_var_map]
      exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [witt_polynomial_weighted_sum, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact coeff_mul_constant_in_submodule V (aeval_coeff_in_submodule_witt_frobenius_coefficients p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a

theorem eval2_aeval_witt_formula {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (e : Fin s → ℤ) (q : mv_poly_ring_witt_verschiebung_filtration R s m)
    (f : R →+* A) (y : option_fin_prod s m → A) :
    eval₂ f y (aeval (witt_polynomial_coefficient_extraction p R e) q) =
      eval₂ f (fun v => (witt_vector_from_y_witt_frobenius_coefficients p y (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
          ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (option_fin_prod s m) R)) = f :=
    RingHom.ext fun r => by simp
  show eval₂Hom f y (aeval (witt_polynomial_coefficient_extraction p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, witt_polynomial_coefficient_extraction]
  rw [← WittVector.map_coeff, witt_vector_map_commutes_witt_frobenius_coefficients_3]
  simp

theorem unit_power_identity_witt_frobenius_coefficients {A : Type} [CommRing A] {x₀ x' u₀ h_u_var a t : A} {k₁ k₂ : ℕ} (hx : x₀ * x' = 1)
    (ha : u₀ * a = 1) (ht : t * h_u_var = u₀ ^ 1) (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * h_u_var) :
    x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux

theorem witt_coefficient_frobenius_identity {A : Type} [CommRing A] [CharP A p] (scalar_point_eq_zero : teichmuller_coefficient_identity_witt_coefficient_bounds p) {s m : ℕ}
    (e : Fin s → ℤ)
    (x u' : Fin s → WittVector p A) (u : WittVector p A) (x' t : Fin s → A) (a : A)
    (hx : ∀ i, (x i).coeff 0 * x' i = 1) (ha : u.coeff 0 * a = 1)
    (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (witt_vector_from_y_witt_frobenius_coefficients p (witt_vector_scalar_function p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i).coeff n =
      x' i ^ p ^ n * (x i).coeff n := by
  have hα : WittVector.truncate (m + 1) (one_point_coords p 1 fun j =>
      witt_vector_scalar_function p (m := m) u u' a (fun i => t i * a) (none, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p a * u) := by
    rw [valuation_weight_filtration.witt_truncate_eq_iff]
    intro j hj
    rw [valuation_weight_filtration.teichmuller_times_witt_coeff]
    rcases j with _ | j
    · rw [witt_vector_zeroth_coeff, pow_zero, pow_one]
      linear_combination -ha
    · rw [witt_vector_jth_coeff p _ _ (by omega : j < m)]
      rfl
  have hβ : WittVector.truncate (m + 1)
      (one_point_coords p 1 fun j => witt_vector_scalar_function p (m := m) u u' a (fun i => t i * a) (some i, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (t i * a) * u' i) := by
    rw [valuation_weight_filtration.witt_truncate_eq_iff]
    intro j hj
    rw [valuation_weight_filtration.teichmuller_times_witt_coeff]
    rcases j with _ | j
    · rw [witt_vector_zeroth_coeff, pow_zero, pow_one]
      linear_combination -ha - a * ht i
    · rw [witt_vector_jth_coeff p _ _ (by omega : j < m)]
      rfl
  have pred_trace : WittVector.truncate (m + 1)
      (witt_vector_from_y_witt_frobenius_coefficients p (witt_vector_scalar_function p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [witt_vector_from_y_witt_frobenius_coefficients, map_mul, map_pow, hα, hβ, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat =
      u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, witt_vector_pow_zeroth_coeff, witt_vector_pow_zeroth_coeff] at h
  have hc : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i * a :=
      unit_power_identity_witt_frobenius_coefficients (hx i) ha (ht i) h0
  rw [valuation_weight_filtration.witt_truncate_eq_iff.1 pred_trace n hn, ← hc,
      ← scalar_point_eq_zero A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn,
    valuation_weight_filtration.teichmuller_times_witt_coeff]

theorem witt_eval2_factorization {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ}
    (u : WittVector p A)
    (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A) (ha : u.coeff 0 * a = 1)
    (v : option_fin_prod s m) :
    witt_eval_substitution p (m := m) u u' t (Sum.inl (none, 0)) ^ power_bound_fn p v * witt_vector_scalar_function p u u' a
        (fun i => t i * a) v =
      eval₂ f (witt_eval_substitution p u u' t) (witt_poly_var_map p R v) := by
  obtain ⟨_ | i, j⟩ := v
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [witt_poly_var_map, witt_vector_scalar_function, power_bound_fn, eval₂_X, witt_eval_substitution, Sum.elim_inl, Option.elim_none,
        Fin.val_zero,
      Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [witt_poly_var_map, witt_vector_scalar_function, power_bound_fn, eval₂_mul, eval₂_pow, eval₂_X, witt_eval_substitution, Sum.elim_inl,
        Sum.elim_inr,
      Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h

end bounded_height_framework.height_bound_implications.subalgebra_extension_existence.witt_frobenius_coefficients

open MvPolynomial bounded_height_framework.height_bound_implications.subalgebra_extension_existence.witt_frobenius_coefficients in
theorem bounded_height_framework.height_bound_implications.subalgebra_extension_existence.main_theorem_char_p_3 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    bounded_height_framework.height_bound_implications.subalgebra_extension_existence.final_bound_from_witt_and_eval p K := by
  intro p _ K _ _ scalar_point_eq_zero h_ring_hypothesis R _ _ s m W V q hV hW e
  unfold bounded_height_framework.height_bound_implications.subalgebra_extension_existence.witt_congruence_condition
  refine ⟨witt_polynomial_weighted_sum p R W e q, witt_poly_coefficients_in_submodule p e q V hV, witt_poly_weight_bound p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have hz : bounded_height_framework.height_bound_implications.subalgebra_extension_existence.witt_eval_substitution p u u' t (Sum.inl (none, 0) : bounded_height_framework.height_bound_implications.subalgebra_extension_existence.index_type_witt_coefficient_bounds s m) =
      u.coeff 0 := by
    simp [bounded_height_framework.height_bound_implications.subalgebra_extension_existence.witt_eval_substitution]
  have key := h_ring_hypothesis R A (option_fin_prod s m) (bounded_height_framework.height_bound_implications.subalgebra_extension_existence.index_type_witt_coefficient_bounds s m) f.toRingHom (power_bound_fn p) W
    (aeval (witt_polynomial_coefficient_extraction p R e) q) (witt_vector_scalar_function p u u' a fun i => t i * a) (witt_poly_var_map p R)
        (bounded_height_framework.height_bound_implications.subalgebra_extension_existence.witt_eval_substitution p u u' t)
    (Sum.inl (none, 0)) (fun b hb => (finsupp_weight_inequality p b).trans (aeval_preserves_weight_bound_witt_frobenius_coefficients p K e q hW b hb))
    (witt_eval2_factorization p f.toRingHom u u' t a ha)
  rw [hz] at key
  rw [witt_polynomial_weighted_sum]
  refine Eq.trans ?_ key
  rw [eval2_aeval_witt_formula]
  congr 2
  funext v
  rw [witt_coefficient_frobenius_identity p scalar_point_eq_zero e x u' u x' t a hx ha ht hrel v.1 (Nat.succ_le_of_lt v.2.isLt),
      mul_comm]
