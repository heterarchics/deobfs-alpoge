import Proofs.scaled_space_membership
import Proofs.witt_truncation_filter

noncomputable section

namespace multivariate_polynomial_homogeneous.substitution_coefficient_estimates

open MvPolynomial valuation_weight_filtration

theorem pderiv_total_degree_le_coeff_nat_abs_norm {σ R : Type} [CommRing R] (i : σ) (P : MvPolynomial σ R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R] {s H : ℕ}

omit [CharP K p] in
theorem witt_vector_eval_coeff_zero_substitution_coefficient_estimates {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
    (z : σ → WittVector p A) (w : σ → R) (hz : ∀ i, (z i).coeff 0 = f (w i))
    (Q : MvPolynomial σ (WittVector p K)) :
    (number_field_height_closure.eval_witt_vector_poly p K z Q).coeff 0 = f (number_field_height_closure.eval_witt_constant_coeff p K w Q) := by
  change WittVector.constantCoeff (number_field_height_closure.eval_witt_vector_poly p K z Q) = f.toRingHom
      (number_field_height_closure.eval_witt_constant_coeff p K w Q)
  rw [number_field_height_closure.eval_witt_vector_poly, eval₂_comp_left, number_field_height_closure.eval_witt_constant_coeff, eval₂_comp_left]
  congr 1
  · ext c
    simp [card_le_pow_self, WittVector.map_coeff]
  · funext i
    simp [hz]

omit [CharP K p] in
private theorem witt_vector_map_commutes_eval {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →+* B) (hφ : ∀ c, φ (algebraMap K A c) = algebraMap K B c) (z : σ → WittVector p A)
    (Q : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ (number_field_height_closure.eval_witt_vector_poly p K z Q) = number_field_height_closure.eval_witt_vector_poly p K
        (fun i => WittVector.map φ (z i)) Q := by
  rw [number_field_height_closure.eval_witt_vector_poly, eval₂_comp_left, number_field_height_closure.eval_witt_vector_poly]
  congr 1
  ext c n
  simp [card_le_pow_self, WittVector.map_coeff, hφ]

variable (p) (m : ℕ)

def witt_vector_cons {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : WittVector p S :=
  WittVector.mk p fun k => Nat.casesOn k x₀ v

def truncate_sequence_witt_vector_filtration_3 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : ℕ → S := fun k => if k < n then v k else 0

def teichmuller_variable (R : Type) [CommRing R] (i : Fin s) (n : ℕ) : number_field_height_closure.mv_polynomial_indexed R s m :=
  if h : n < m then X (i, ⟨n, h⟩) else 0

variable {Φ : number_field_height_closure.filtered_ring K R s H} {g : ℕ} {y : R} {ξ : Fin s → R}

def witt_vector_lift_option (y : R) (ξ : Fin s → R) (n : ℕ) (v : ℕ → number_field_height_closure.mv_polynomial_indexed R s m) :
    Option (Fin s) → WittVector p (number_field_height_closure.mv_polynomial_indexed R s m) :=
  fun o => o.elim (witt_vector_cons p (C y) (truncate_sequence_witt_vector_filtration_3 n v)) fun i =>
    witt_vector_cons p (C (ξ i)) (truncate_sequence_witt_vector_filtration_3 n (teichmuller_variable m R i))

def partial_derivative_eval_substitution_coefficient_estimates (E : number_field_height_closure.implicit_function_data_number_field_height_closure p K Φ g y ξ) (o : Option (Fin s)) : R :=
  number_field_height_closure.eval_witt_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)

def correction_term_substitution_coefficient_estimates (E : number_field_height_closure.implicit_function_data_number_field_height_closure p K Φ g y ξ) (n : ℕ) (v : ℕ → number_field_height_closure.mv_polynomial_indexed R s m) :
    number_field_height_closure.mv_polynomial_indexed R s m :=
  -C (E.u ^ p ^ (n + 1)) * (∑ i, C (partial_derivative_eval_substitution_coefficient_estimates p E (some i) ^ p ^ (n + 1)) * teichmuller_variable m R i n +
    (number_field_height_closure.eval_witt_vector_poly p K (witt_vector_lift_option p m y ξ n v) E.P).coeff (n + 1))

def witt_sequence_step (E : number_field_height_closure.implicit_function_data_number_field_height_closure p K Φ g y ξ) : ℕ → ℕ → number_field_height_closure.mv_polynomial_indexed R s m
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n then correction_term_substitution_coefficient_estimates p m E n (witt_sequence_step E n) else witt_sequence_step E n k

def witt_vector_term (E : number_field_height_closure.implicit_function_data_number_field_height_closure p K Φ g y ξ) (k : ℕ) : number_field_height_closure.mv_polynomial_indexed R s m :=
  witt_sequence_step p m E (k + 1) k

variable {p m}

omit [Fact p.Prime] in
theorem witt_vector_coeff_zero_substitution_coefficient_estimates {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) :
    (witt_vector_cons p x₀ v).coeff 0 = x₀ :=
  rfl

omit [Fact p.Prime] in
theorem witt_vector_coeff_succ_substitution_coefficient_estimates {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) (k : ℕ) :
    (witt_vector_cons p x₀ v).coeff (k + 1) = v k :=
  rfl

private theorem shift_idempotent_substitution_coefficient_estimates {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) :
    truncate_sequence_witt_vector_filtration_3 n (truncate_sequence_witt_vector_filtration_3 n v) = truncate_sequence_witt_vector_filtration_3 n v := by
  funext k
  simp only [truncate_sequence_witt_vector_filtration_3]
  split_ifs <;> rfl

omit [CharP K p] in
private theorem correction_term_shift_invariant (E : number_field_height_closure.implicit_function_data_number_field_height_closure p K Φ g y ξ) (n : ℕ)
    (v : ℕ → number_field_height_closure.mv_polynomial_indexed R s m) :
    correction_term_substitution_coefficient_estimates p m E n (truncate_sequence_witt_vector_filtration_3 n v) = correction_term_substitution_coefficient_estimates p m E n v := by
  have e : witt_vector_lift_option p m y ξ n (truncate_sequence_witt_vector_filtration_3 n v) = witt_vector_lift_option p m y ξ n v := by
    funext o
    simp only [witt_vector_lift_option, shift_idempotent_substitution_coefficient_estimates]
  simp only [correction_term_substitution_coefficient_estimates, e]

omit [CharP K p] in
private theorem sequence_equals_shifted_term (E : number_field_height_closure.implicit_function_data_number_field_height_closure p K Φ g y ξ) (n : ℕ) :
    witt_sequence_step p m E n = truncate_sequence_witt_vector_filtration_3 n (witt_vector_term p m E) := by
  induction n with
  | zero => funext k; simp [witt_sequence_step, truncate_sequence_witt_vector_filtration_3]
  | succ n ih =>
    funext k
    rcases lt_trichotomy k n with h | rfl | h
    · simp [witt_sequence_step, ih, truncate_sequence_witt_vector_filtration_3, h, h.ne, h.trans n.lt_succ_self]
    · simp [witt_sequence_step, truncate_sequence_witt_vector_filtration_3, witt_vector_term]
    · simp [witt_sequence_step, ih, truncate_sequence_witt_vector_filtration_3, h.ne', show ¬k < n by omega, show ¬k < n + 1 by omega]

omit [CharP K p] in
theorem witt_term_self_reference (E : number_field_height_closure.implicit_function_data_number_field_height_closure p K Φ g y ξ) (n : ℕ) :
    witt_vector_term p m E n = correction_term_substitution_coefficient_estimates p m E n (witt_vector_term p m E) := by
  rw [← correction_term_shift_invariant, ← sequence_equals_shifted_term]
  simp [witt_vector_term, witt_sequence_step]

theorem coeff_beyond_zero_via_eval (E : number_field_height_closure.implicit_function_data_number_field_height_closure p K Φ g y ξ) {A : Type} [CommRing A]
    [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hP : ∀ j ≤ m,
      (number_field_height_closure.eval_witt_vector_poly p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) :
    ∀ n ≤ m, ∀ k < n, Y.coeff (k + 1) =
      eval₂ f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) (witt_vector_term p m E k) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intros
    exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set z : Option (Fin s) → WittVector p A := fun o => o.elim Y x
  set φ : number_field_height_closure.mv_polynomial_indexed R s m →+* A :=
    eval₂Hom f.toRingHom fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)
  have phi_eq_f : ∀ r, φ (C r) = f r := fun r => by simp [φ]
  have h_phi_le_s : ∀ c, φ (algebraMap K (number_field_height_closure.mv_polynomial_indexed R s m) c) = algebraMap K A c := by
    intro c
    rw [MvPolynomial.algebraMap_apply, phi_eq_f]
    exact f.commutes c
  have h_phi_coeff_eq : ∀ i n, n < m → φ (teichmuller_variable m R i n) = (x i).coeff (n + 1) := by
    intro i n h
    simp [teichmuller_variable, h, φ]
  have eventually_near_zero_2 : ∀ o, (number_field_height_closure.eval_witt_vector_poly p K z (pderiv o E.P)).coeff 0 = f (partial_derivative_eval_substitution_coefficient_estimates p E o) :=
    fun o => witt_vector_eval_coeff_zero_substitution_coefficient_estimates f _ _ (by rintro (_ | i) <;> simp [z, hY, hx]) _
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih (by omega) k hk
    have pred_trace : ∀ o, matroid_isomorphism.alg_ev_map k (z o) = WittVector.map φ (witt_vector_lift_option p m y ξ k (witt_vector_term p m E) o) := by
      rintro (_ | i) <;> ext (_ | j)
      · simp [z, matroid_isomorphism.alg_ev_map, WittVector.map_coeff, witt_vector_lift_option, witt_vector_coeff_zero_substitution_coefficient_estimates, hY, phi_eq_f]
      · simp only [z, matroid_isomorphism.alg_ev_map, WittVector.coeff_mk, WittVector.map_coeff, witt_vector_lift_option, Option.elim,
          witt_vector_coeff_succ_substitution_coefficient_estimates, truncate_sequence_witt_vector_filtration_3]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, ih (by omega) j h]
          rfl
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
      · simp [z, matroid_isomorphism.alg_ev_map, WittVector.map_coeff, witt_vector_lift_option, witt_vector_coeff_zero_substitution_coefficient_estimates, hx, phi_eq_f]
      · simp only [z, matroid_isomorphism.alg_ev_map, WittVector.coeff_mk, WittVector.map_coeff, witt_vector_lift_option, Option.elim,
          witt_vector_coeff_succ_substitution_coefficient_estimates, truncate_sequence_witt_vector_filtration_3]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, h_phi_coeff_eq i j (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    have hT := multivariate_polynomial_homogeneous.eval2_coeff_decomposition_witt p (card_le_pow_self p K A) z E.P k
    change (number_field_height_closure.eval_witt_vector_poly p K z E.P).coeff (k + 1) =
      ∑ o, (number_field_height_closure.eval_witt_vector_poly p K z (pderiv o E.P)).coeff 0 ^ p ^ (k + 1) * (z o).coeff (k + 1) +
        (number_field_height_closure.eval_witt_vector_poly p K (fun o => matroid_isomorphism.alg_ev_map k (z o)) E.P).coeff (k + 1) at hT
    rw [hP _ hn, funext pred_trace, ← witt_vector_map_commutes_eval φ h_phi_le_s, WittVector.map_coeff, Fintype.sum_option] at hT
    simp only [eventually_near_zero_2, z, Option.elim_none, Option.elim_some] at hT
    have hu : (f E.u * f (partial_derivative_eval_substitution_coefficient_estimates p E none)) ^ p ^ (k + 1) = 1 := by
      rw [← map_mul, partial_derivative_eval_substitution_coefficient_estimates, E.eval_witt_eq_one, map_one, one_pow]
    change Y.coeff (k + 1) = φ (witt_vector_term p m E k)
    rw [witt_term_self_reference, correction_term_substitution_coefficient_estimates]
    simp only [map_mul, map_neg, map_add, map_sum, map_pow, phi_eq_f, h_phi_coeff_eq _ _ (show k < m by omega)]
    linear_combination (-f E.u ^ p ^ (k + 1)) * hT - Y.coeff (k + 1) * hu

end multivariate_polynomial_homogeneous.substitution_coefficient_estimates
