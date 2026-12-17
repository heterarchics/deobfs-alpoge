module
public import Proofs.witt_filtration_graded

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_pole_structure
open MvPolynomial valuation_weight_filtration

namespace witt_vector_filtration

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem pderiv_total_degree_le_polynomial_l1_norm_height {σ R : Type} [CommRing R] [DecidableEq σ] (i : σ) (P : MvPolynomial σ R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem alg_valuation_pow (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) : x ^ n ∈ Φ.F (a * n) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact Φ.mul ih hx

theorem witt_polynomial_eval_in_filtration {σ : Type} [Fintype σ] (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) {x : σ → R} (hx : ∀ i, x i ∈ Φ.F 1)
    (Q : MvPolynomial σ (WittVector p K)) : eval_constant_coeff p K x Q ∈ Φ.F Q.totalDegree := by
  classical
  rw [eval_constant_coeff, eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  have hc : ((algebraMap K R).comp WittVector.constantCoeff) (Q.coeff d) ∈ Φ.F 0 := by
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have H_product_rule : ∀ t : Finset σ, ∏ i ∈ t, x i ^ d i ∈ Φ.F (∑ i ∈ t, d i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert j t hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact Φ.mul (by simpa using alg_valuation_pow Φ (hx j) (d j)) ih
  have hd' : ∑ i, d i ≤ Q.totalDegree := by
    have := le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (by simp)] at this
  exact Φ.mono hd' (by simpa using Φ.mul hc (H_product_rule Finset.univ))

theorem witt_poly_coeff_zero_commutes_with_alg_hom {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (z : σ → WittVector p A)
    (w : σ → R) (hz : ∀ i, (z i).coeff 0 = f (w i)) (Q : MvPolynomial σ (WittVector p K)) :
    (eval_witt_poly p K z Q).coeff 0 = f (eval_constant_coeff p K w Q) := by
  change WittVector.constantCoeff (eval_witt_poly p K z Q) = f.toRingHom (eval_constant_coeff p K w Q)
  rw [eval_witt_poly, eval₂_comp_left, eval_constant_coeff, eval₂_comp_left]
  congr 1
  · ext c
    simp [card_le_pow_self, WittVector.map_coeff]
  · funext i; simp [hz]

theorem witt_vector_map_commutes_with_eval {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (φ : A →+* B)
    (hφ : ∀ c, φ (algebraMap K A c) = algebraMap K B c) (z : σ → WittVector p A)
    (Q : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ (eval_witt_poly p K z Q) = eval_witt_poly p K (fun i => WittVector.map φ (z i)) Q := by
  rw [eval_witt_poly, eval₂_comp_left, eval_witt_poly]
  congr 1
  ext c n
  simp [card_le_pow_self, WittVector.map_coeff, hφ]


section Construction
variable (p) (m : ℕ)

def witt_vector_cons {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : WittVector p S :=
  WittVector.mk p fun k => Nat.casesOn k x₀ v

def truncate_sequence_witt_vector_filtration_3 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : ℕ → S := fun k => if k < n then v k else 0

def variable_selector_witt_vector_filtration_3 (R : Type) [CommRing R] (i : Fin s) (n : ℕ) : mv_poly_ring_witt_verschiebung_filtration R s m :=
  if h : n < m then X (i, ⟨n, h⟩) else 0

variable {Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H} {g : ℕ} {y : R} {ξ : Fin s → R}

def witt_vector_from_option_witt_vector_filtration_3 (y : R) (ξ : Fin s → R) (n : ℕ) (v : ℕ → mv_poly_ring_witt_verschiebung_filtration R s m) :
    Option (Fin s) → WittVector p (mv_poly_ring_witt_verschiebung_filtration R s m) :=
  fun o => o.elim (witt_vector_cons p (C y) (truncate_sequence_witt_vector_filtration_3 n v)) fun i => witt_vector_cons p (C (ξ i)) (truncate_sequence_witt_vector_filtration_3 n (variable_selector_witt_vector_filtration_3 m R i))

def partial_derivative_eval_witt_vector_filtration_3 (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) (o : Option (Fin s)) : R :=
  eval_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)

def correction_term_witt_vector_filtration_3 (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) (n : ℕ) (v : ℕ → mv_poly_ring_witt_verschiebung_filtration R s m) : mv_poly_ring_witt_verschiebung_filtration R s m :=
  -C (E.u ^ p ^ (n + 1)) * (∑ i, C (partial_derivative_eval_witt_vector_filtration_3 p E (some i) ^ p ^ (n + 1)) * variable_selector_witt_vector_filtration_3 m R i n +
    (eval_witt_poly p K (witt_vector_from_option_witt_vector_filtration_3 p m y ξ n v) E.P).coeff (n + 1))

def witt_vector_approximation (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) : ℕ → ℕ → mv_poly_ring_witt_verschiebung_filtration R s m
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n then correction_term_witt_vector_filtration_3 p m E n (witt_vector_approximation E n) else witt_vector_approximation E n k

def witt_coefficient (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) (k : ℕ) : mv_poly_ring_witt_verschiebung_filtration R s m := witt_vector_approximation p m E (k + 1) k

variable {p m}

omit [Fact p.Prime] in
theorem witt_vector_cons_coeff_zero {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : (witt_vector_cons p x₀ v).coeff 0 = x₀ := rfl

omit [Fact p.Prime] in
theorem witt_vector_cons_coeff_succ {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) (k : ℕ) :
    (witt_vector_cons p x₀ v).coeff (k + 1) = v k := rfl

theorem truncate_idempotent {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : truncate_sequence_witt_vector_filtration_3 n (truncate_sequence_witt_vector_filtration_3 n v) = truncate_sequence_witt_vector_filtration_3 n v := by
  funext k; simp only [truncate_sequence_witt_vector_filtration_3]; split_ifs <;> rfl

theorem correction_term_truncation_invariant (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) (n : ℕ) (v : ℕ → mv_poly_ring_witt_verschiebung_filtration R s m) :
    correction_term_witt_vector_filtration_3 p m E n (truncate_sequence_witt_vector_filtration_3 n v) = correction_term_witt_vector_filtration_3 p m E n v := by
  have e : witt_vector_from_option_witt_vector_filtration_3 p m y ξ n (truncate_sequence_witt_vector_filtration_3 n v) = witt_vector_from_option_witt_vector_filtration_3 p m y ξ n v := by
    funext o; simp only [witt_vector_from_option_witt_vector_filtration_3, truncate_idempotent]
  simp only [correction_term_witt_vector_filtration_3, e]

theorem approximation_is_truncation (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) (n : ℕ) : witt_vector_approximation p m E n = truncate_sequence_witt_vector_filtration_3 n (witt_coefficient p m E) := by
  induction n with
  | zero => funext k; simp [witt_vector_approximation, truncate_sequence_witt_vector_filtration_3]
  | succ n ih =>
    funext k
    by_cases hk : k = n
    · subst hk; simp [witt_vector_approximation, truncate_sequence_witt_vector_filtration_3, witt_coefficient]
    · have e : witt_vector_approximation p m E (n + 1) k = witt_vector_approximation p m E n k := by simp [witt_vector_approximation, hk]
      rw [e, ih]; simp only [truncate_sequence_witt_vector_filtration_3]
      by_cases h : k < n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem witt_coefficient_recursive_equation (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) (n : ℕ) : witt_coefficient p m E n = correction_term_witt_vector_filtration_3 p m E n (witt_coefficient p m E) := by
  have e : witt_coefficient p m E n = correction_term_witt_vector_filtration_3 p m E n (witt_vector_approximation p m E n) := by simp [witt_coefficient, witt_vector_approximation]
  rw [e, approximation_is_truncation, correction_term_truncation_invariant]

theorem witt_coefficient_formula_witt_vector_filtration_3 [CharP K p] (hTop : coeff_recursion_formula p) (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hP : ∀ j ≤ m, (eval_witt_poly p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) :
    ∀ n ≤ m, ∀ k < n, Y.coeff (k + 1) =
      eval₂ f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) (witt_coefficient p m E k) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intros; exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set φ : mv_poly_ring_witt_verschiebung_filtration R s m →+* A := eval₂Hom f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) with hφ
  have phi_eq_f : ∀ r, φ (C r) = f r := fun r => by simp [φ]
  have h_phi_le_s : ∀ c, φ (algebraMap K (mv_poly_ring_witt_verschiebung_filtration R s m) c) = algebraMap K A c := fun c => by
    rw [MvPolynomial.algebraMap_apply, phi_eq_f]; exact f.commutes c
  have h_phi_coeff_eq : ∀ i n, n < m → φ (variable_selector_witt_vector_filtration_3 m R i n) = (x i).coeff (n + 1) := by
    intro i n h; simp [variable_selector_witt_vector_filtration_3, h, φ]
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn k hk
    have ih' := ih (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih' k hk
    have pred_trace : ∀ o, matroid_isomorphism.trace_and_rank_formula k ((fun o : Option (Fin s) => o.elim Y x) o) =
        WittVector.map φ (witt_vector_from_option_witt_vector_filtration_3 p m y ξ k (witt_coefficient p m E) o) := by
      intro o
      ext j
      rcases o with _ | i <;> rcases j with _ | j
      · simp [matroid_isomorphism.trace_and_rank_formula, WittVector.map_coeff, witt_vector_from_option_witt_vector_filtration_3, witt_vector_cons_coeff_zero, hY, phi_eq_f]
      · simp only [matroid_isomorphism.trace_and_rank_formula, WittVector.coeff_mk, WittVector.map_coeff, witt_vector_from_option_witt_vector_filtration_3, Option.elim, witt_vector_cons_coeff_succ, truncate_sequence_witt_vector_filtration_3]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, ih' j h]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
      · simp [matroid_isomorphism.trace_and_rank_formula, WittVector.map_coeff, witt_vector_from_option_witt_vector_filtration_3, witt_vector_cons_coeff_zero, hx, phi_eq_f]
      · simp only [matroid_isomorphism.trace_and_rank_formula, WittVector.coeff_mk, WittVector.map_coeff, witt_vector_from_option_witt_vector_filtration_3, Option.elim, witt_vector_cons_coeff_succ, truncate_sequence_witt_vector_filtration_3]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, h_phi_coeff_eq i j (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    have hT := hTop (WittVector p K) A (Option (Fin s)) (card_le_pow_self p K A) (fun o => o.elim Y x) E.P k
    change (eval_witt_poly p K _ E.P).coeff (k + 1) = ∑ o, (eval_witt_poly p K _ (pderiv o E.P)).coeff 0 ^ p ^ (k + 1) * _ +
      (eval_witt_poly p K (fun o => matroid_isomorphism.trace_and_rank_formula k _) E.P).coeff (k + 1) at hT
    rw [hP _ hn, funext pred_trace, ← witt_vector_map_commutes_with_eval φ h_phi_le_s, WittVector.map_coeff, Fintype.sum_option] at hT
    have h_pos_zero_two : ∀ o, (eval_witt_poly p K (fun o : Option (Fin s) => o.elim Y x) (pderiv o E.P)).coeff 0 = f (partial_derivative_eval_witt_vector_filtration_3 p E o) :=
      fun o => witt_poly_coeff_zero_commutes_with_alg_hom f _ _ (by rintro (_ | i) <;> simp [hY, hx]) _
    simp only [h_pos_zero_two, Option.elim_none, Option.elim_some] at hT
    have hu : f E.u * f (partial_derivative_eval_witt_vector_filtration_3 p E none) = 1 := by rw [← map_mul, partial_derivative_eval_witt_vector_filtration_3, E.hu, map_one]
    change Y.coeff (k + 1) = φ (witt_coefficient p m E k)
    rw [witt_coefficient_recursive_equation, correction_term_witt_vector_filtration_3, map_mul, map_neg, phi_eq_f, map_add, map_sum]
    simp only [map_mul, phi_eq_f, map_pow, h_phi_coeff_eq _ _ (show k < m by omega)]
    have hq : f E.u ^ p ^ (k + 1) * f (partial_derivative_eval_witt_vector_filtration_3 p E none) ^ p ^ (k + 1) = 1 := by rw [← mul_pow, hu, one_pow]
    linear_combination (-f E.u ^ p ^ (k + 1)) * hT - Y.coeff (k + 1) * hq

end Construction

section Ball
variable {S : Type} [CommRing S] {Φ : step_function_structure_entropy_decomposition_determinant S}

omit [Fact p.Prime] in
theorem filtration_monotone_in_level_witt_vector_filtration_3 (hΦ : Monotone Φ.F) {α m : ℕ} {γ γ' : ℤ} (h : γ ≤ γ') {a : WittVector p S}
    (ha : witt_coefficient_filter_condition p Φ α γ m a) : witt_coefficient_filter_condition p Φ α γ' m a := fun j hj =>
  hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem teichmuller_plus_tail_decomposition (w : WittVector p S) :
    WittVector.teichmuller p (w.coeff 0) + witt_vector_cons p 0 (fun k => w.coeff (k + 1)) = w := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [witt_vector_cons_coeff_zero]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ (by omega), witt_vector_cons_coeff_succ, zero_add]
  · rintro (_ | n)
    · right; rfl
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)

variable [CharP S p]

theorem filtration_mul_closed_witt_vector_filtration_3 (hW : witt_filtration_transfer_statement p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ δ : ℤ} {a b : WittVector p S}
    (ha : witt_coefficient_filter_condition p Φ α γ m a) (hb : witt_coefficient_filter_condition p Φ α δ m b) : witt_coefficient_filter_condition p Φ α (γ + δ) m (a * b) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (B.mul ((hB _ _).2 ha) ((hB _ _).2 hb))

theorem filtration_sum_closed (hW : witt_filtration_transfer_statement p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ : ℤ} {ι : Type} (t : Finset ι)
    {a : ι → WittVector p S} (ha : ∀ i ∈ t, witt_coefficient_filter_condition p Φ α γ m (a i)) : witt_coefficient_filter_condition p Φ α γ m (∑ i ∈ t, a i) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (AddSubgroup.sum_mem _ fun i hi => (hB _ _).2 (ha i hi))

theorem filtration_sum_coeff_bound (hW : witt_filtration_transfer_statement p) (hΦ : Monotone Φ.F) {α m : ℕ} {ι : Type} (t : Finset ι)
    (a : ι → WittVector p S) {γ τ : ℤ} {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (ha : ∀ i ∈ t, witt_coefficient_filter_condition p Φ α γ m (a i)) (hc : ∀ i ∈ t, (a i).coeff j ∈ Φ.F τ)
    (hτ : (γ - α + α * j) * (p : ℤ) ^ j ≤ τ) : (∑ i ∈ t, a i).coeff j ∈ Φ.F τ := by
  have h1 := hΦ hτ ((hW S Φ α m hΦ).2.2 γ ι t a ha j hj1 hjm)
  have h2 : ∑ i ∈ t, (a i).coeff j ∈ Φ.F τ := AddSubgroup.sum_mem _ hc
  simpa using add_mem h1 h2

theorem filtration_eval2_and_taylor_remainder (hW : witt_filtration_transfer_statement p) (hT : multivariate_polynomial_filtration_bound) (hΦ : Monotone Φ.F) {α m : ℕ}
    {Λ σ : Type} [CommRing Λ] [Fintype σ] [DecidableEq σ] (c : Λ →+* WittVector p S)
    (hc : ∀ x, witt_coefficient_filter_condition p Φ α 0 m (c x)) {κ δ g : ℕ} {a h : σ → WittVector p S}
    (ha : ∀ i, witt_coefficient_filter_condition p Φ α κ m (a i)) (hh : ∀ i, witt_coefficient_filter_condition p Φ α (-(δ : ℤ)) m (h i))
    (P : MvPolynomial σ Λ) (hP : P.totalDegree ≤ g) :
    witt_coefficient_filter_condition p Φ α ((κ * g : ℕ) : ℤ) m (eval₂ c a P) ∧
      witt_coefficient_filter_condition p Φ α ((κ * g : ℕ) - 2 * (δ : ℤ)) m
        (eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i) := by
  obtain ⟨B, b_le_approximation, hB⟩ := (hW S Φ α m hΦ).1
  have := hT Λ (WittVector p S) σ c B κ δ g a h P b_le_approximation (fun x => (hB _ _).2 (hc x))
    (fun i => ⟨(hB _ _).2 (ha i), (hB _ _).2 (hh i)⟩) hP
  exact ⟨(hB _ _).1 this.1, (hB _ _).1 this.2⟩

end Ball

section diophantine_approximation_main_results
variable {m g : ℕ} {Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H} {y : R} {ξ : Fin s → R}

theorem inductive_coefficient_filtration_bound [CharP (mv_poly_ring_witt_verschiebung_filtration R s m) p] (hW : witt_filtration_transfer_statement p) (h_filtration_bound : multivariate_polynomial_filtration_bound)
    (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : step_function_structure_entropy_decomposition_determinant (mv_poly_ring_witt_verschiebung_filtration R s m)} (hΨ : Monotone Ψ.F)
    (h_filter_map : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (psi_x_eq_phi : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - degree_weight_function_witt_verschiebung_filtration g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    {j : ℕ} (hj : j < m)
    (ih : ∀ k < j, witt_coefficient p m E k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (eval_witt_poly p K (witt_vector_from_option_witt_vector_filtration_3 p m y ξ j (witt_coefficient p m E)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  set z := witt_vector_from_option_witt_vector_filtration_3 p m y ξ j (witt_coefficient p m E) with z_def
  set a : Option (Fin s) → WittVector p (mv_poly_ring_witt_verschiebung_filtration R s m) := fun o => WittVector.teichmuller p ((z o).coeff 0)
    with ha_def
  set h : Option (Fin s) → WittVector p (mv_poly_ring_witt_verschiebung_filtration R s m) := fun o => witt_vector_cons p 0 (fun k => (z o).coeff (k + 1))
    with h_sum_eq_9
  have hz : z = a + h := funext fun o => (teichmuller_plus_tail_decomposition (z o)).symm
  have norm_nonneg_z : ∀ o, (z o).coeff 0 = C (o.elim y ξ) := by rintro (_ | i) <;> rfl
  have hα' : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set τ : ℤ := (α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1) with tau_def_proof
  have hle : ∀ X : ℤ, X ≤ α * (j + 1) - 5 * g → X * (p : ℤ) ^ (j + 1) ≤ τ :=
    fun X hX => mul_le_mul_of_nonneg_right hX hq
  have hj1 : 1 ≤ j + 1 := by omega
  have hjm : j + 1 ≤ m := by omega
  have hc : ∀ α' x, witt_coefficient_filter_condition p Ψ α' 0 m (card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration R s m) x) := by
    intro α' x k _
    rw [card_le_pow_self, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    refine hΨ (by positivity) (h_filter_map 0 _ ?_)
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have ha : ∀ α' o, witt_coefficient_filter_condition p Ψ α' ((1 : ℕ) : ℤ) m (a o) := by
    intro α' o k _
    rcases k with _ | k
    · simp only [ha_def, WittVector.teichmuller_coeff_zero, norm_nonneg_z]
      have : o.elim y ξ ∈ Φ.F 1 := by rcases o with _ | i; exacts [E.mem.1, E.mem.2.1 i]
      simpa using h_filter_map 1 _ this
    · rw [ha_def, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hh : ∀ o, witt_coefficient_filter_condition p Ψ α (-((3 * g : ℕ) : ℤ)) m (h o) := by
    intro o k hk
    rcases k with _ | k
    · exact zero_mem _
    rw [h_sum_eq_9, witt_vector_cons_coeff_succ]
    rcases o with _ | i
    · change truncate_sequence_witt_vector_filtration_3 j (witt_coefficient p m E) k ∈ _
      simp only [truncate_sequence_witt_vector_filtration_3]
      split_ifs with hkj
      · exact hΨ (le_of_eq (by push_cast; ring)) (ih k hkj)
      · exact zero_mem _
    · change truncate_sequence_witt_vector_filtration_3 j (variable_selector_witt_vector_filtration_3 m R i) k ∈ _
      simp only [truncate_sequence_witt_vector_filtration_3]
      split_ifs with hkj
      · have hX := psi_x_eq_phi (i, ⟨k, by omega⟩)
        rw [show variable_selector_witt_vector_filtration_3 m R i k = X (i, ⟨k, by omega⟩) by simp [variable_selector_witt_vector_filtration_3, show k < m by omega]]
        refine hΨ ?_ hX
        have : (3 * g : ℤ) ≤ degree_weight_function_witt_verschiebung_filtration g E.i₀ i := by
          unfold degree_weight_function_witt_verschiebung_filtration; split_ifs <;> push_cast <;> omega
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · exact zero_mem _
  have h_coeff_vanishes : ∀ o, (h o).coeff (j + 1) = 0 := by
    intro o
    rw [h_sum_eq_9, witt_vector_cons_coeff_succ]
    rcases o with _ | i
    · change truncate_sequence_witt_vector_filtration_3 j (witt_coefficient p m E) j = 0; simp [truncate_sequence_witt_vector_filtration_3]
    · change truncate_sequence_witt_vector_filtration_3 j (variable_selector_witt_vector_filtration_3 m R i) j = 0; simp [truncate_sequence_witt_vector_filtration_3]
  have h_deg_le_2 : E.P.totalDegree ≤ g := E.deg.le
  have total_coeff_degree : ∀ o, (pderiv o E.P).totalDegree ≤ g := fun o => (pderiv_total_degree_le_polynomial_l1_norm_height o E.P).trans h_deg_le_2
  have hI : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g →
      coeff_in_filter_scaled Ψ (g : ℤ) m (eval_witt_poly p K a Q) := by
    intro Q hQ k hk
    have := (filtration_eval2_and_taylor_remainder hW h_filtration_bound hΨ (α := 0) (card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration R s m)) (hc 0) (κ := 1) (δ := 0)
      (h := 0) (ha 0) (fun _ k _ => by simp) Q hQ).1 k hk
    simpa [eval_witt_poly] using this
  have hball := (hW (mv_poly_ring_witt_verschiebung_filtration R s m) Ψ α m hΨ).2.1
  have h_coeff_zero_2 : (eval_witt_poly p K a E.P).coeff 0 = 0 := by
    rw [witt_poly_coeff_zero_commutes_with_alg_hom (IsScalarTower.toAlgHom K R (mv_poly_ring_witt_verschiebung_filtration R s m)) a (fun o => o.elim y ξ)
      (fun o => by simp [ha_def, norm_nonneg_z, MvPolynomial.algebraMap_eq]) E.P, E.zero, map_zero]
  have hPa : witt_coefficient_filter_condition p Ψ α ((g : ℤ) - α) m (eval_witt_poly p K a E.P) := (hball _ _ (hI _ h_deg_le_2)).2 h_coeff_zero_2
  set b : Option (Fin s) → WittVector p (mv_poly_ring_witt_verschiebung_filtration R s m) := fun o => eval_witt_poly p K a (pderiv o E.P) with b_def_3
  set tb : Option (Fin s) → WittVector p (mv_poly_ring_witt_verschiebung_filtration R s m) := fun o => WittVector.teichmuller p ((b o).coeff 0)
    with h_rewrite
  set vb : Option (Fin s) → WittVector p (mv_poly_ring_witt_verschiebung_filtration R s m) := fun o => witt_vector_cons p 0 (fun k => (b o).coeff (k + 1))
    with h_rewrite_2
  have product_valuation_bound_relation_valuation_construction : ∀ o, witt_coefficient_filter_condition p Ψ α (g : ℤ) m (tb o) := by
    intro o
    refine (hball _ _ fun k hk => ?_).1
    rcases k with _ | k
    · simpa [h_rewrite] using hI _ (total_coeff_degree o) 0 (Nat.zero_le _)
    · rw [h_rewrite, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hvb : ∀ o, witt_coefficient_filter_condition p Ψ α ((g : ℤ) - α) m (vb o) := by
    intro o
    refine (hball _ _ (fun k hk => ?_)).2 rfl
    rcases k with _ | k
    · exact zero_mem _
    · rw [h_rewrite_2, witt_vector_cons_coeff_succ]; exact hI _ (total_coeff_degree o) (k + 1) hk
  have hR := (filtration_eval2_and_taylor_remainder hW h_filtration_bound hΨ (α := α) (card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration R s m)) (hc α) (κ := 1) (δ := 3 * g)
    (ha α) hh E.P h_deg_le_2).2
  have hsplit : eval_witt_poly p K z E.P = eval_witt_poly p K a E.P + ∑ o, tb o * h o + ∑ o, vb o * h o +
      (eval₂ (card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration R s m)) (a + h) E.P - eval₂ (card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration R s m)) a E.P -
        ∑ o, eval₂ (card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration R s m)) a (pderiv o E.P) * h o) := by
    have e : ∀ o, eval₂ (card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration R s m)) a (pderiv o E.P) * h o = tb o * h o + vb o * h o := by
      intro o; rw [← add_mul]; exact congrArg (· * h o) (teichmuller_plus_tail_decomposition (b o)).symm
    rw [Finset.sum_congr rfl fun o _ => e o, Finset.sum_add_distrib, hz]
    simp only [eval_witt_poly]
    abel
  rw [hsplit]
  have analytic_approx : witt_coefficient_filter_condition p Ψ α (g : ℤ) m (eval_witt_poly p K a E.P) := filtration_monotone_in_level_witt_vector_filtration_3 hΨ (by linarith) hPa
  have iterated_tower_bounds_2 : witt_coefficient_filter_condition p Ψ α ((g : ℤ) + -((3 * g : ℕ) : ℤ)) m (∑ o, tb o * h o) :=
    filtration_sum_closed hW hΨ _ fun o _ => filtration_mul_closed_witt_vector_filtration_3 hW hΨ (product_valuation_bound_relation_valuation_construction o) (hh o)
  have implies_chain_step : witt_coefficient_filter_condition p Ψ α (((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) m (∑ o, vb o * h o) :=
    filtration_sum_closed hW hΨ _ fun o _ => filtration_mul_closed_witt_vector_filtration_3 hW hΨ (hvb o) (hh o)
  have c1 : (eval_witt_poly p K a E.P).coeff (j + 1) ∈ Ψ.F τ :=
    hΨ (hle _ (by push_cast; linarith)) (hPa (j + 1) hjm)
  have c2 : (∑ o, tb o * h o).coeff (j + 1) ∈ Ψ.F τ := by
    refine filtration_sum_coeff_bound hW hΨ _ _ (γ := (g : ℤ) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => filtration_mul_closed_witt_vector_filtration_3 hW hΨ (product_valuation_bound_relation_valuation_construction o) (hh o)) (fun o _ => ?_) (hle _ (by push_cast; linarith))
    rw [h_rewrite, teichmuller_times_witt_coeff, h_coeff_vanishes, mul_zero]; exact zero_mem _
  have matrix_divisibility_implies_subspace_preservation : (∑ o, vb o * h o).coeff (j + 1) ∈ Ψ.F τ :=
    filtration_sum_coeff_bound hW hΨ _ _ (γ := ((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => filtration_mul_closed_witt_vector_filtration_3 hW hΨ (hvb o) (hh o))
      (fun o _ => hΨ (hle _ (by push_cast; linarith)) (filtration_mul_closed_witt_vector_filtration_3 hW hΨ (hvb o) (hh o) (j + 1) hjm))
      (hle _ (by push_cast; linarith))
  have four_element_fin_vector := hΨ (hle _ (by push_cast; linarith)) (hR (j + 1) hjm)
  have cumulative_implication := filtration_monotone_in_level_witt_vector_filtration_3 hΨ (γ' := (g : ℤ)) (by push_cast; linarith) hR
  have := filtration_sum_coeff_bound hW hΨ (Finset.univ : Finset (Fin 4)) ![eval_witt_poly p K a E.P, ∑ o, tb o * h o,
      ∑ o, vb o * h o, eval₂ (card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration R s m)) (a + h) E.P - eval₂ (card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration R s m)) a E.P -
        ∑ o, eval₂ (card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration R s m)) a (pderiv o E.P) * h o] (γ := (g : ℤ)) hj1 hjm
    (by intro i _; fin_cases i
        · exact analytic_approx
        · exact filtration_monotone_in_level_witt_vector_filtration_3 hΨ (by push_cast; linarith) iterated_tower_bounds_2
        · exact filtration_monotone_in_level_witt_vector_filtration_3 hΨ (by push_cast; linarith) implies_chain_step
        · exact cumulative_implication)
    (by intro i _; fin_cases i
        · exact c1
        · exact c2
        · exact matrix_divisibility_implies_subspace_preservation
        · exact four_element_fin_vector)
    (hle _ (by push_cast; linarith))
  simpa [Fin.sum_univ_four, add_assoc] using this

theorem power_and_frobenius_filtration_bound [CharP (mv_poly_ring_witt_verschiebung_filtration R s m) p] (hW : witt_filtration_transfer_statement p) (h_filtration_bound : multivariate_polynomial_filtration_bound)
    (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : step_function_structure_entropy_decomposition_determinant (mv_poly_ring_witt_verschiebung_filtration R s m)} (hΨ : Monotone Ψ.F)
    (h_filter_map : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (psi_x_eq_phi : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - degree_weight_function_witt_verschiebung_filtration g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (hg : 0 < g) (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * witt_coefficient p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) ∧
      witt_coefficient p m E j ∈ Ψ.F ((α * (j + 1) - 3 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hT := inductive_coefficient_filtration_bound hW h_filtration_bound E hα hΨ h_filter_map psi_x_eq_phi hj fun k hk => (IH k hk (by omega)).2
  have hx1 : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i); exacts [E.mem.1, E.mem.2.1 i]
  have group_action_jet_smoothness : ∀ o, partial_derivative_eval_witt_vector_filtration_3 p E o ∈ Φ.F (g - 1) := fun o =>
    Φ.mono (by have := pderiv_total_degree_le_polynomial_l1_norm_height o E.P; have := E.deg; omega) (witt_polynomial_eval_in_filtration Φ hx1 _)
  have hM : E.M ∈ Φ.F g := neg_mem (Φ.mono (by omega) (Φ.mul E.mem.2.2.1 (group_action_jet_smoothness (some E.i₀))))
  have hw : -E.u' ∈ Φ.F 1 := neg_mem E.mem.2.2.2
  have h_mul_vec_zero : E.M' * E.u = -E.u' := by
    have := E.hu; simp only [implicit_function_data_witt_verschiebung_filtration.M']; linear_combination (-E.u') * this
  have m_le_m_sq : E.M * E.M' = 1 := by
    have h1 := E.hu; have h2 := E.hu'; simp only [implicit_function_data_witt_verschiebung_filtration.M, implicit_function_data_witt_verschiebung_filtration.M']
    linear_combination (E.u' * eval_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * h1 + h2
  set q := p ^ (j + 1) with hq_def
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set S := ∑ i, C (partial_derivative_eval_witt_vector_filtration_3 p E (some i) ^ q) * variable_selector_witt_vector_filtration_3 m R i j
  set T := (eval_witt_poly p K (witt_vector_from_option_witt_vector_filtration_3 p m y ξ j (witt_coefficient p m E)) E.P).coeff (j + 1)
  have key : C (E.M' ^ q) * witt_coefficient p m E j = -(C ((-E.u') ^ q) * (S + T)) := by
    rw [witt_coefficient_recursive_equation, correction_term_witt_vector_filtration_3, ← h_mul_vec_zero, mul_pow, map_mul]; ring
  have hS : C ((-E.u') ^ q) * S ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rw [← mul_assoc, ← map_mul, ← mul_pow]
    have hX := psi_x_eq_phi (i, ⟨j, hj⟩)
    rw [show variable_selector_witt_vector_filtration_3 m R i j = X (i, ⟨j, hj⟩) by simp [variable_selector_witt_vector_filtration_3, hj]]
    by_cases hi : i = E.i₀
    · subst hi
      have h1 : -E.u' * partial_derivative_eval_witt_vector_filtration_3 p E (some E.i₀) = -1 := by
        have := E.hu'; simp only [partial_derivative_eval_witt_vector_filtration_3]; linear_combination -this
      rw [h1]
      have hC := h_filter_map _ _ (alg_valuation_pow Φ (neg_mem Φ.one) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp [degree_weight_function_witt_verschiebung_filtration]
    · have hC := h_filter_map _ _ (alg_valuation_pow Φ (Φ.mono (show 1 + (g - 1) ≤ 4 * g by omega) (Φ.mul hw (group_action_jet_smoothness (some i)))) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp only [degree_weight_function_witt_verschiebung_filtration, ite_eq_right hi, hq_def]; push_cast; ring
  have h_mem_filter : C ((-E.u') ^ q) * T ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have hC := h_filter_map _ _ (alg_valuation_pow Φ hw q)
    refine hΨ ?_ (Ψ.mul hC hT)
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    rw [hq_def]; push_cast; nlinarith
  have h1 : C (E.M' ^ q) * witt_coefficient p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have := add_mem hS h_mem_filter
    rw [← mul_add] at this
    rw [key]; exact neg_mem this
  refine ⟨h1, ?_⟩
  have e : witt_coefficient p m E j = C (E.M ^ q) * (C (E.M' ^ q) * witt_coefficient p m E j) := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, m_le_m_sq, one_pow, map_one, one_mul]
  rw [e]
  refine hΨ (le_of_eq ?_) (Ψ.mul (h_filter_map _ _ (alg_valuation_pow Φ hM q)) h1)
  rw [hq_def]; push_cast; ring

end diophantine_approximation_main_results

end witt_vector_filtration

open witt_vector_filtration in
theorem witt_filtration_exists_for_field (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : witt_vector_filtration p K := by
  intro hW h_filtration_bound hTop h_intro_68 s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => witt_coefficient p m E j, fun α hα j => ?_, fun A _ _ f Y x hY hx hP j =>
    witt_coefficient_formula_witt_vector_filtration_3 hTop E f Y x hY hx hP (j + 1) j.isLt j (Nat.lt_succ_self _)⟩
  obtain ⟨Ψ, h_psi_prop, hΨ, h_filter_map, psi_x_eq_phi⟩ := h_intro_68 s H m g α R Φ E.i₀
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (mv_poly_ring_witt_verschiebung_filtration R s m) := ⟨fun a b => by ext; exact Subsingleton.elim _ _⟩
    exact (hΨ _ _).1 (by rw [Subsingleton.elim (C _ * _) 0]; exact zero_mem _)
  have : CharP (mv_poly_ring_witt_verschiebung_filtration R s m) p := charP_of_injective_algebraMap (algebraMap K (mv_poly_ring_witt_verschiebung_filtration R s m)).injective p
  exact (hΨ _ _).1 (power_and_frobenius_filtration_bound hW h_filtration_bound E hα h_psi_prop h_filter_map psi_x_eq_phi hg j j.isLt).1

end bounded_height_framework.height_bound_implications.bounded_pole_structure
