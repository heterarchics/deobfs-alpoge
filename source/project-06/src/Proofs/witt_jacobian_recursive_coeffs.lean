module
public import Proofs.witt_vector_jacobian
public import Proofs.witt_verschiebung_valuation
public import Proofs.witt_verschiebung_boundedness
public import Proofs.witt_coefficient_filter_bound
public import Proofs.witt_vector_filtration_eval

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.four_distinct_indices.witt_vector_jacobian_system

open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.bounded_pole_structure bounded_height_framework.height_bound_implications.bounded_pole_structure.witt_vector_frobenius
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_eval_hom_witt_vector_polynomial_idioms)

section combinatorial_structure_probabilistic_independence_bounds_2

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}

def witt_jacobian_matrix (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K) :=
  Matrix.of fun i l => (pderiv l (f i)).map (WittVector.constantCoeff (p := p) (R := K))

variable {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
  [IsScalarTower K (MvPolynomial (Fin s) K) F]

def variable_selector_graded_filters_and_witt_jacobian (m k : ℕ) (l : Fin s) : mv_poly_ring_witt_verschiebung_filtration F s m := if h : k < m then X (l, ⟨k, h⟩) else 0

def witt_vector_from_coeffs (m : ℕ) (e : ℕ → Fin s → mv_poly_ring_witt_verschiebung_filtration F s m) (l : Fin s) : WittVector p (mv_poly_ring_witt_verschiebung_filtration F s m) :=
  one_point_coords p (C (algebraMap _ F (X l : MvPolynomial (Fin s) K))) fun k : Fin m => e k l

def inverse_jacobian_entry (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (k : ℕ) (i l : Fin s) : F :=
  ((algebraMap _ F (witt_jacobian_matrix p f).det)⁻¹ * algebraMap _ F ((witt_jacobian_matrix p f).adjugate i l)) ^ p ^ (k + 1)

def correction_term_graded_filters_and_witt_jacobian (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ)
    (e : ℕ → Fin s → mv_poly_ring_witt_verschiebung_filtration F s m) (k : ℕ) (i : Fin s) : mv_poly_ring_witt_verschiebung_filtration F s m :=
  ∑ l, C (inverse_jacobian_entry p f k i l) * (variable_selector_graded_filters_and_witt_jacobian m k l -
    (eval₂ (card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration F s m)) (fun l' => matroid_isomorphism.sqrt_eight_lambda_eta k (witt_vector_from_coeffs (K := K) p m e l')) (f l)).coeff (k + 1))

def recursive_witt_coefficients (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ) : ℕ → Fin s → mv_poly_ring_witt_verschiebung_filtration F s m :=
  recursive_step_def (correction_term_graded_filters_and_witt_jacobian p f m)

omit [Fact p.Prime] [CharP K p] [Algebra K F] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem ghost_component_congruence_graded_filters_and_witt_jacobian (m : ℕ) {e e' : ℕ → Fin s → mv_poly_ring_witt_verschiebung_filtration F s m} {k : ℕ}
    (h : ∀ n < k, e n = e' n) (l : Fin s) :
    matroid_isomorphism.sqrt_eight_lambda_eta k (witt_vector_from_coeffs (K := K) p m e l) = matroid_isomorphism.sqrt_eight_lambda_eta k (witt_vector_from_coeffs (K := K) p m e' l) := by
  refine WittVector.ext fun n => ?_
  rw [truncate_coeff, truncate_coeff]
  split_ifs with hn
  · rcases n with _ | n
    · rfl
    · change (if h : n < m then e (⟨n, h⟩ : Fin m) l else 0) =
        (if h : n < m then e' (⟨n, h⟩ : Fin m) l else 0)
      split_ifs with hm
      · exact congrFun (h n (by omega)) l
      · rfl
  · rfl

omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem iterated_frobenius_polynomial_identity (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m k : ℕ) :
    recursive_witt_coefficients (F := F) p f m k = correction_term_graded_filters_and_witt_jacobian p f m (recursive_witt_coefficients p f m) k := by
  unfold recursive_witt_coefficients
  refine recursive_step_unfold_witt_vector_frobenius_3 _ (fun e e' k h => ?_) k
  unfold correction_term_graded_filters_and_witt_jacobian
  have ht : (fun l' => matroid_isomorphism.sqrt_eight_lambda_eta k (witt_vector_from_coeffs (K := K) p m e l')) =
      fun l' => matroid_isomorphism.sqrt_eight_lambda_eta k (witt_vector_from_coeffs (K := K) p m e' l') :=
    funext (ghost_component_congruence_graded_filters_and_witt_jacobian p m h)
  rw [ht]

omit [CharP K p] in
theorem eval_coefficient_filter_bound {S : Type} [CommRing S] [CharP S p] [Algebra K S] (Ψ : step_function_structure_entropy_decomposition_determinant S)
    (h_psi_prop : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K S r ∈ Ψ.F 0) (κ α β g : ℕ)
    (P : MvPolynomial (Fin s) (WittVector p K)) (hP : P.totalDegree ≤ g)
    (b : Fin s → WittVector p S)
    (j : ℕ) (corollary_Q : ∀ l, (b l).coeff 0 ∈ Ψ.F κ)
    (hb : ∀ l n, 1 ≤ n → n ≤ j → (b l).coeff n ∈ Ψ.F ((α * n - β : ℤ) * (p : ℤ) ^ n))
    (hbz : ∀ l n, j < n → (b l).coeff n = 0) (μ : ℤ) (h1 : (κ * g : ℤ) ≤ μ)
    (h2 : (κ * g - α + α * (j + 1) : ℤ) ≤ μ) (h3 : (κ * g - 2 * β + α * (j + 1) : ℤ) ≤ μ) :
    (eval₂ (card_le_pow_self p K S) b P).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
  classical
  obtain ⟨⟨Ψ₁, psi_component, h_next_bound⟩, hI₁, h_derivation_rule⟩ := witt_main_result p S Ψ α (j + 1) h_psi_prop
  obtain ⟨⟨h_val_order, h_valuation_3, h_decomp_3⟩, hI₀, -⟩ := witt_main_result p S Ψ 0 (j + 1) h_psi_prop
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have coeff_filter : ∀ (γ : ℤ) w, coeff_in_filter_scaled Ψ γ (j + 1) w → w ∈ Ψ₁.F γ := fun γ w h => (h_next_bound γ w).2 (hI₁ γ w h).1
  have coeff_filter_subset : ∀ (γ : ℤ) w, coeff_in_filter_scaled Ψ γ (j + 1) w → w ∈ h_val_order.F γ := fun γ w h => (h_decomp_3 γ w).2 (hI₀ γ w h).1
  have shift : ∀ (γ : ℤ) w, coeff_in_filter_scaled Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (h_next_bound _ w).2 ((hI₁ γ w h).2 h0)
  have coeff_in_filter_succ : ∀ (γ : ℤ) w, w ∈ h_val_order.F γ → coeff_in_filter_scaled Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (h_decomp_3 γ w).1 h k hk
  have h_valuation_order : ∀ (γ : ℤ) (t : S), t ∈ Ψ.F γ → coeff_in_filter_scaled Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, coeff_in_filter_scaled Ψ 0 (j + 1) (card_le_pow_self p K S r) := by
    intro r k _
    rw [zero_mul, card_le_pow_self, WittVector.map_coeff]
    exact hc _
  set c := card_le_pow_self p K S with h_c_def_2
  have hc₁ : ∀ r, c r ∈ Ψ₁.F 0 := fun r => coeff_filter 0 _ (hcst r)
  have hc₀ : ∀ r, c r ∈ h_val_order.F 0 := fun r => coeff_filter_subset 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Fin s → WittVector p S,
      ∀ o, a o = WittVector.teichmuller p ((b o).coeff 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin s → WittVector p S, ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (b o).coeff k := ⟨_, fun _ => rfl⟩
  have h_sqrt8_lambda_eta : ∀ o, b o = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact coeff_filter _ _ (h_valuation_order _ _ (corollary_Q o))
  have ha₀ : ∀ o, a o ∈ h_val_order.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact coeff_filter_subset _ _ (h_valuation_order _ _ (corollary_Q o))
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((β : ℕ) : ℤ)) := by
    intro o
    refine (h_next_bound _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with transition_matrix_existence
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      by_cases hnj : n + 1 ≤ j
      · convert hb o (n + 1) (by omega) hnj using 2
        push_cast; ring
      · rw [hbz o (n + 1) (by omega)]
        exact zero_mem _
  obtain ⟨hPa, lin_diff_eq⟩ := multivariate_polynomial_filtration_bound_conclusion (WittVector p K) (WittVector p S) (Fin s) c Ψ₁ κ β g a h P
    psi_component hc₁ (fun o => ⟨ha₁ o, hh₁ o⟩) hP
  have h_total_degree_3 : ∀ Q : MvPolynomial (Fin s) (WittVector p K), Q.totalDegree ≤ g →
      eval₂ c a Q ∈ h_val_order.F ((κ * g : ℕ) : ℤ) := fun Q hQ =>
    (multivariate_polynomial_filtration_bound_conclusion (WittVector p K) (WittVector p S) (Fin s) c h_val_order κ 0 g a 0 Q
      h_valuation_3 hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
  obtain ⟨tt, h_norm_sq_nonneg⟩ : ∃ tt : Fin s → WittVector p S, ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have h_proj_orth : ∀ o, (pderiv o P).totalDegree ≤ g := fun o => (pderiv_total_degree_le_polynomial_l1_norm_height o P).trans hP
  have h_coeff_filter : ∀ o, coeff_in_filter_scaled Ψ ((κ * g : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [h_norm_sq_nonneg]; exact h_valuation_order _ _ (by simpa using coeff_in_filter_succ _ _ (h_total_degree_3 _ (h_proj_orth o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o P) - tt o ∈ Ψ₁.F (((κ * g : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (coeff_in_filter_succ _ _ (sub_mem (h_total_degree_3 _ (h_proj_orth o)) (coeff_filter_subset _ _ (h_coeff_filter o)))) ?_
    change WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o P) - tt o) = 0
    rw [map_sub, h_norm_sq_nonneg]
    exact sub_eq_zero.2 rfl
  obtain ⟨meet_step_sub, hp1, hp2, hp3, nonneg_eight_m0⟩ : ∃ meet_step_sub : Bool × Option (Fin s) → WittVector p S,
      meet_step_sub (false, none) = eval₂ c a P ∧
      meet_step_sub (true, none) = eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o ∧
      (∀ o, meet_step_sub (false, some o) = tt o * h o) ∧
      (∀ o, meet_step_sub (true, some o) = (eval₂ c a (pderiv o P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o)
        (eval₂ c a P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) P = ∑ x, meet_step_sub x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun ideal_O_mul_vec_closed => meet_step_sub (true, ideal_O_mul_vec_closed)),
      Fintype.sum_option (fun ideal_O_mul_vec_closed => meet_step_sub (false, ideal_O_mul_vec_closed)), hp1, hp2]
    simp only [hp3, nonneg_eight_m0]
    have e1 : ∑ o, eval₂ c a (pderiv o P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have cast_mul_eq : (((κ * g : ℕ) : ℤ)) = (κ * g : ℤ) := by push_cast; ring
  have beta_ne_zero : (0 : ℤ) ≤ β := Int.natCast_nonneg β
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Fin s))),
      witt_coefficient_filter_condition p Ψ α ((κ * g : ℕ) : ℤ) (j + 1) (meet_step_sub x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (h_next_bound _ _).1 hPa
    · rw [hp3]
      exact (h_next_bound _ _).1 (psi_component (by linarith) (Ψ₁.mul (coeff_filter _ _ (h_coeff_filter o)) (hh₁ o)))
    · rw [hp2]; exact (h_next_bound _ _).1 (psi_component (by linarith) lin_diff_eq)
    · rw [nonneg_eight_m0]; exact (h_next_bound _ _).1 (psi_component (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have h_apply_2 := h_derivation_rule ((κ * g : ℕ) : ℤ) _ Finset.univ meet_step_sub hball (j + 1) (by omega) le_rfl
  have tag_of : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ + α * ((j + 1 : ℕ) : ℤ) ≤ μ →
      w.coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    exact h_psi_prop (mul_le_mul_of_nonneg_right hγ (pow_nonneg hp _)) ((h_next_bound γ w).1 hw (j + 1) le_rfl)
  have h_deg : ∀ x, (meet_step_sub x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]
      have h0 := coeff_in_filter_succ _ _ (h_total_degree_3 P hP) (j + 1) le_rfl
      exact h_psi_prop (mul_le_mul_of_nonneg_right (by rw [cast_mul_eq]; exact h1) (pow_nonneg hp _)) h0
    · rw [hp3, h_norm_sq_nonneg, valuation_weight_filtration.teichmuller_times_witt_coeff, hh]
      simp [hbz o (j + 1) (by omega)]
    · rw [hp2]; exact tag_of _ _ lin_diff_eq (by push_cast at h3 ⊢; linarith)
    · rw [nonneg_eight_m0]; exact tag_of _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by push_cast at h2 ⊢; linarith)
  have hle : (((κ * g : ℕ) : ℤ) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      μ * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast at h2 ⊢; linarith) (pow_nonneg hp _)
  have height_sum_bound_5 : (∑ x, meet_step_sub x).coeff (j + 1) - ∑ x, (meet_step_sub x).coeff (j + 1) +
      ∑ x, (meet_step_sub x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) :=
    add_mem (h_psi_prop hle h_apply_2) (sum_mem fun x _ => h_deg x)
  rw [sub_add_cancel] at height_sum_bound_5
  rw [show b = a + h from funext h_sqrt8_lambda_eta, hsum]
  exact height_sum_bound_5

omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem iterated_operator_filtration_bound (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (g : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) [CharP (mv_poly_ring_witt_verschiebung_filtration F s m) p] (Ψ : step_function_structure_entropy_decomposition_determinant (mv_poly_ring_witt_verschiebung_filtration F s m))
    (h_psi_prop : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K (mv_poly_ring_witt_verschiebung_filtration F s m) r ∈ Ψ.F 0) (κ α β τ : ℕ)
    (h0 : ∀ l, C (algebraMap _ F (X l : MvPolynomial (Fin s) K)) ∈ Ψ.F κ)
    (hM : ∀ k i l, C (inverse_jacobian_entry p f k i l) ∈ Ψ.F (τ * (p : ℤ) ^ (k + 1)))
    (hY : ∀ k l, k < m → variable_selector_graded_filters_and_witt_jacobian m k l ∈ Ψ.F ((α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1)))
    (hα : κ * g + β + τ ≤ α) (hβ : κ * g + τ ≤ β) :
    ∀ k < m, ∀ i, recursive_witt_coefficients p f m k i ∈ Ψ.F ((α * (k + 1) - β : ℤ) * (p : ℤ) ^ (k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  have h_8g_le_alpha : (κ * g + β + τ : ℤ) ≤ α := by exact_mod_cast hα
  have h_kg_tau_le_beta : (κ * g + τ : ℤ) ≤ β := by exact_mod_cast hβ
  have transition_matrix_existence : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  rw [iterated_frobenius_polynomial_identity, correction_term_graded_filters_and_witt_jacobian]
  have hsplit : ((α * (k + 1) - β : ℤ)) * (p : ℤ) ^ (k + 1) =
      (τ : ℤ) * (p : ℤ) ^ (k + 1) + (α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1) := by ring
  rw [hsplit]
  refine sum_mem fun l _ => Ψ.mul (hM k i l) (sub_mem (hY k l hk) ?_)
  refine eval_coefficient_filter_bound p Ψ h_psi_prop hc κ α β g (f l) (hf l) _ k ?_ ?_ ?_ _ ?_ ?_ ?_
  · intro l'
    rw [truncate_coeff, ite_eq_left_of_eq_true _ _ (eq_true (Nat.zero_le k))]
    exact h0 l'
  · intro l' n hn1 hnk
    rw [truncate_coeff, ite_eq_left_of_eq_true _ _ (eq_true hnk)]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have h_lt_m : n' < m := by omega
    have e : (witt_vector_from_coeffs (K := K) p m (recursive_witt_coefficients (F := F) p f m) l').coeff (n' + 1) =
        recursive_witt_coefficients (F := F) p f m n' l' := by
      change (if h : n' < m then recursive_witt_coefficients p f m ((⟨n', h⟩ : Fin m) : ℕ) l' else 0) = _
      simp only [h_lt_m, dite_true]
    rw [e]
    convert ih n' (by omega) h_lt_m l' using 2
    push_cast
    ring
  · intro l' n hn
    rw [truncate_coeff, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · nlinarith
  · linarith
  · linarith

end combinatorial_structure_probabilistic_independence_bounds_2

section Universal

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}

omit [CharP K p] in
theorem witt_eval_zero_coeff {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    (witt_eval_hom_witt_vector_polynomial_idioms p K x P).coeff 0 =
      aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) := by
  change WittVector.constantCoeff (p := p) (eval₂ (WittVector.map (algebraMap K A)) x P) = _
  rw [eval₂_comp_left, aeval_def, eval₂_map]
  congr 1

omit [CharP K p] in
theorem witt_eval_map_commute {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (ψ : A →ₐ[K] B) (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map (ψ : A →+* B) (witt_eval_hom_witt_vector_polynomial_idioms p K x P) =
      witt_eval_hom_witt_vector_polynomial_idioms p K (fun l => WittVector.map (ψ : A →+* B) (x l)) P := by
  change WittVector.map _ (eval₂ _ x P) = eval₂ _ _ P
  rw [eval₂_comp_left]
  congr 1
  refine RingHom.ext fun r => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff]

theorem frobenius_matrix_inverse_identity {L : Type} [Field L] [CharP L p] (n : ℕ) (d : L) (hd : d ≠ 0)
    (A J : Matrix (Fin s) (Fin s) L) (a_prod_dvd_j : A * J = d • 1) (z : Fin s → L) (i : Fin s) :
    ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l' = z i := by
  classical
  have key : ∀ l', ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n = if i = l' then 1 else 0 := by
    intro l'
    have e1 : ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n =
        (∑ l, d⁻¹ * A i l * J l l') ^ p ^ n := by
      rw [sum_pow_char_pow]
      exact Finset.sum_congr rfl fun l _ => (mul_pow _ _ _).symm
    have e2 : ∑ l, d⁻¹ * A i l * J l l' = d⁻¹ * (A * J) i l' := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e1, e2, a_prod_dvd_j, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one, inv_mul_cancel₀ hd, one_pow]
    · rw [mul_zero, mul_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  calc ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l'
      = ∑ l', (∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n) * z l' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = z i := by simp [key]

theorem witt_coefficient_recovery (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
    [IsScalarTower K (MvPolynomial (Fin s) K) F]
    {L : Type} [Field L] [Algebra K L] (term_njqfah : F →+* L) (x : Fin s → WittVector p L)
    (gal_embeddings_transitivity : ∀ a : MvPolynomial (Fin s) K, term_njqfah (algebraMap _ F a) = aeval (fun l => (x l).coeff 0) a)
    (hΔ : aeval (fun l => (x l).coeff 0) (witt_jacobian_matrix p f).det ≠ 0) (m : ℕ) :
    ∀ k < m, ∀ i, eval₂ term_njqfah (fun v : Fin s × Fin m => (witt_eval_hom_witt_vector_polynomial_idioms p K x (f v.1)).coeff (v.2 + 1))
      (recursive_witt_coefficients (F := F) p f m k i) = (x i).coeff (k + 1) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  set y : Fin s × Fin m → L := fun v => (witt_eval_hom_witt_vector_polynomial_idioms p K x (f v.1)).coeff (v.2 + 1) with hy
  set φ : mv_poly_ring_witt_verschiebung_filtration F s m →+* L := eval₂Hom term_njqfah y with hφ
  have phi_decomposition : ∀ Q, eval₂ term_njqfah y Q = φ Q := fun Q => rfl
  have phi_eq_f : ∀ r, φ (C r) = term_njqfah r := fun r => eval₂_C _ _ _
  have h_phi_coeff_eq : ∀ v, φ (X v) = y v := fun v => eval₂_X _ _ _
  have h_phi_le_s : ∀ r : K, term_njqfah (algebraMap K F r) = algebraMap K L r := by
    intro r
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin s) K) F, gal_embeddings_transitivity,
      MvPolynomial.algebraMap_eq, aeval_C]
  have is_unit_preserved_under_ring_map : ∀ w : WittVector p K, WittVector.map φ (card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration F s m) w) = card_le_pow_self p K L w := by
    intro w
    refine WittVector.ext fun n => ?_
    rw [card_le_pow_self, card_le_pow_self, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, phi_eq_f, h_phi_le_s]
  set combined_map_first_component : MvPolynomial (Fin s) K →+* L := (aeval fun l => (x l).coeff 0).toRingHom with psi_zero_eq
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  rw [phi_decomposition]
  have h_log_height_bound_8 : ∀ l', matroid_isomorphism.sqrt_eight_lambda_eta k (x l') =
      WittVector.map φ (matroid_isomorphism.sqrt_eight_lambda_eta k (witt_vector_from_coeffs (K := K) p m (recursive_witt_coefficients (F := F) p f m) l')) := by
    intro l'
    refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, truncate_coeff, truncate_coeff]
    split_ifs with hn
    · rcases n with _ | n
      · change (x l').coeff 0 = φ (C (algebraMap _ F (X l' : MvPolynomial (Fin s) K)))
        rw [phi_eq_f, gal_embeddings_transitivity, aeval_X]
      · have hnm : n < m := by omega
        change (x l').coeff (n + 1) = φ (if h : n < m then recursive_witt_coefficients (F := F) p f m n l' else 0)
        simp only [hnm, ↓reduceDIte]
        rw [← phi_decomposition, ih n (by omega) hnm l']
    · rw [map_zero]
  have hL := witt_vector_main_result_2 p multivariate_polynomial_filtration_bound_conclusion (WittVector p K) L (Fin s) (card_le_pow_self p K L) x
  have h_prod_bound : ∀ l, φ ((eval₂ (card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration F s m))
      (fun l' => matroid_isomorphism.sqrt_eight_lambda_eta k (witt_vector_from_coeffs (K := K) p m (recursive_witt_coefficients (F := F) p f m) l')) (f l)).coeff (k + 1)) =
      (eval₂ (card_le_pow_self p K L) (fun l' => matroid_isomorphism.sqrt_eight_lambda_eta k (x l')) (f l)).coeff (k + 1) := by
    intro l
    rw [← WittVector.map_coeff, eval₂_comp_left]
    congr 2
    · exact RingHom.ext is_unit_preserved_under_ring_map
    · funext l'
      exact (h_log_height_bound_8 l').symm
  have left_kernel_of_one_minus_eps : ∀ l l', (eval₂ (card_le_pow_self p K L) x (pderiv l' (f l))).coeff 0 = combined_map_first_component (witt_jacobian_matrix p f l l') :=
    fun l l' => witt_eval_zero_coeff p x _
  have opaque_theorem_in_namespace_Y : ∀ l, y (l, ⟨k, hk⟩) -
      (eval₂ (card_le_pow_self p K L) (fun l' => matroid_isomorphism.sqrt_eight_lambda_eta k (x l')) (f l)).coeff (k + 1) =
      ∑ l', combined_map_first_component (witt_jacobian_matrix p f l l') ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    have h := hL (f l) k
    simp only [left_kernel_of_one_minus_eps] at h
    change (eval₂ (card_le_pow_self p K L) x (f l)).coeff (k + 1) - _ = _
    rw [h]
    ring
  have a_prod_dvd_j : ((witt_jacobian_matrix p f).adjugate.map combined_map_first_component) * ((witt_jacobian_matrix p f).map combined_map_first_component) = combined_map_first_component (witt_jacobian_matrix p f).det • 1 := by
    have h := congrArg (RingHom.mapMatrix combined_map_first_component) (Matrix.adjugate_mul (witt_jacobian_matrix p f))
    rw [map_mul] at h
    refine h.trans ?_
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [iterated_frobenius_polynomial_identity, correction_term_graded_filters_and_witt_jacobian, map_sum]
  have log_height_bound_2 : ∀ l, φ (C (inverse_jacobian_entry p f k i l) * (variable_selector_graded_filters_and_witt_jacobian m k l -
      (eval₂ (card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration F s m))
        (fun l' => matroid_isomorphism.sqrt_eight_lambda_eta k (witt_vector_from_coeffs (K := K) p m (recursive_witt_coefficients (F := F) p f m) l'))
        (f l)).coeff (k + 1))) =
      ((combined_map_first_component (witt_jacobian_matrix p f).det)⁻¹ * ((witt_jacobian_matrix p f).adjugate.map combined_map_first_component) i l) ^ p ^ (k + 1) *
        ∑ l', ((witt_jacobian_matrix p f).map combined_map_first_component) l l' ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    rw [map_mul, map_sub, h_prod_bound, phi_eq_f, variable_selector_graded_filters_and_witt_jacobian]
    simp only [hk, ↓reduceDIte]
    rw [h_phi_coeff_eq, opaque_theorem_in_namespace_Y, inverse_jacobian_entry, map_pow, map_mul, map_inv₀, gal_embeddings_transitivity, gal_embeddings_transitivity]
    rfl
  simp only [log_height_bound_2]
  exact frobenius_matrix_inverse_identity p (k + 1) _ hΔ _ _ a_prod_dvd_j _ i

def universal_witt_vector_generator (s : ℕ) : Fin s → WittVector p (MvPolynomial (Fin s × ℕ) K) :=
  fun l => WittVector.mk p fun n => X (l, n)

theorem local_ring_instance_setup (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hΔ : (witt_jacobian_matrix p f).det ≠ 0) (m : ℕ) (k : ℕ) (hk : k < m) (i : Fin s) :
    letI U := MvPolynomial (Fin s × ℕ) K
    letI F := FractionRing (MvPolynomial (Fin s) K)
    letI L := FractionRing U
    letI ι₀ : MvPolynomial (Fin s) K →+* L :=
      (algebraMap U L).comp (rename fun l : Fin s => (l, 0)).toRingHom
    ∃ hι : Function.Injective ι₀,
      eval₂ (IsFractionRing.lift hι) (fun v : Fin s × Fin m =>
          algebraMap U L ((witt_eval_hom_witt_vector_polynomial_idioms p K (universal_witt_vector_generator p s) (f v.1)).coeff (v.2 + 1)))
        (recursive_witt_coefficients (F := F) p f m k i) = algebraMap U L (X (i, k + 1)) := by
  classical
  have h_aeval_eq_8 : Function.Injective (rename fun l : Fin s => ((l, 0) : Fin s × ℕ) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s × ℕ) K) :=
    rename_injective _ fun a b h => by simpa using congrArg Prod.fst h
  have hι : Function.Injective ((algebraMap (MvPolynomial (Fin s × ℕ) K)
      (FractionRing (MvPolynomial (Fin s × ℕ) K))).comp
      (rename fun l : Fin s => ((l, 0) : Fin s × ℕ)).toRingHom) :=
    (IsFractionRing.injective _ _).comp h_aeval_eq_8
  refine ⟨hι, ?_⟩
  set U := MvPolynomial (Fin s × ℕ) K
  set L := FractionRing U
  let shifted_weierstrass_p_weierstrass_curve_parametrization : Fin s → WittVector p L := fun l => WittVector.map (algebraMap U L) (universal_witt_vector_generator p s l)
  have hx0 : ∀ l, (shifted_weierstrass_p_weierstrass_curve_parametrization l).coeff 0 = algebraMap U L (X (l, 0)) := fun l => by
    simp [shifted_weierstrass_p_weierstrass_curve_parametrization, universal_witt_vector_generator, WittVector.map_coeff]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ a : MvPolynomial (Fin s) K, aeval (fun l => (shifted_weierstrass_p_weierstrass_curve_parametrization l).coeff 0) a =
      algebraMap U L (rename (fun l : Fin s => ((l, 0) : Fin s × ℕ)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r => rw [aeval_C, rename_C, IsScalarTower.algebraMap_apply K U L]; rfl
    | add a b ha hb => simp [ha, hb]
    | mul_X a l ha =>
      simp only [map_mul, aeval_X, rename_X]
      rw [ha, hx0]
  have gal_embeddings_transitivity : ∀ a : MvPolynomial (Fin s) K,
      IsFractionRing.lift hι (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)) a) =
      aeval (fun l => (shifted_weierstrass_p_weierstrass_curve_parametrization l).coeff 0) a := by
    intro a
    rw [IsFractionRing.lift_algebraMap, homogeneous_form_eval_diophantine_approximation_main_2]
    rfl
  have delta_ne_zero_4 : aeval (fun l => (shifted_weierstrass_p_weierstrass_curve_parametrization l).coeff 0) (witt_jacobian_matrix p f).det ≠ 0 := by
    rw [← gal_embeddings_transitivity]
    exact fun h => hΔ ((injective_iff_map_eq_zero
      (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)))).1
      (IsFractionRing.injective _ _) _ ((map_eq_zero _).1 h))
  have hy : (fun v : Fin s × Fin m =>
      algebraMap U L ((witt_eval_hom_witt_vector_polynomial_idioms p K (universal_witt_vector_generator p s) (f v.1)).coeff (v.2 + 1)))
      = fun v => (witt_eval_hom_witt_vector_polynomial_idioms p K shifted_weierstrass_p_weierstrass_curve_parametrization (f v.1)).coeff (v.2 + 1) := by
    funext v
    change _ = (witt_eval_hom_witt_vector_polynomial_idioms p K (fun l => WittVector.map ((IsScalarTower.toAlgHom K U L : U →ₐ[K] L) :
      U →+* L) (universal_witt_vector_generator p s l)) (f v.1)).coeff _
    rw [← witt_eval_map_commute, WittVector.map_coeff]
    rfl
  rw [hy, witt_coefficient_recovery p f _ shifted_weierstrass_p_weierstrass_curve_parametrization gal_embeddings_transitivity delta_ne_zero_4 m k hk i]
  change (WittVector.map (algebraMap U L) (universal_witt_vector_generator p s i)).coeff (k + 1) = _
  rw [WittVector.map_coeff]
  rfl

end Universal

end bounded_height_framework.V.four_distinct_indices.witt_vector_jacobian_system
