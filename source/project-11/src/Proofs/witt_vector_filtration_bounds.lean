import Proofs.witt_vector_polynomial_4
import Proofs.lattice_linear_form
import Proofs.witt_vector_filtration_8
import Proofs.taylor_bound_condition

noncomputable section

namespace multivariate_polynomial_homogeneous.substitution_coefficient_estimates

open MvPolynomial valuation_weight_filtration

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

section Ball

variable {S : Type} [CommRing S] {Φ : step_function_structure_entropy_decomposition_determinant S} {α m : ℕ}

private theorem witt_vector_decomposition_substitution_coefficient_estimates (w : WittVector p S) :
    WittVector.teichmuller p (w.coeff 0) + witt_vector_cons p 0 (fun k => w.coeff (k + 1)) = w := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [witt_vector_coeff_zero_substitution_coefficient_estimates]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos, witt_vector_coeff_succ_substitution_coefficient_estimates, zero_add]
  · rintro (_ | n)
    · exact Or.inr (witt_vector_coeff_zero_substitution_coefficient_estimates _ _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos)

private theorem witt_vector_sum_coeff_filter (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι)
    (c : ι → WittVector p S) {γ τ : ℤ} {j : ℕ} (hj : j ≤ m)
    (h : ∀ i ∈ t, coefficients_in_filtered_subgroup p Φ α γ m (c i)) (hc : ∀ i ∈ t, (c i).coeff j ∈ Φ.F τ)
    (hτ : (γ - α + α * j) * (p : ℤ) ^ j ≤ τ) : (∑ i ∈ t, c i).coeff j ∈ Φ.F τ := by
  simpa using add_mem (hΦ hτ (coefficients_in_filtered_subgroup.witt_vector_sum_coeff_filtration hΦ t c h hj)) (sum_mem hc)

private theorem witt_vector_eval2_filtration [CharP S p] (hΦ : Monotone Φ.F) {Λ σ : Type} [CommRing Λ]
    [Fintype σ] (c : Λ →+* WittVector p S) (hc : ∀ x, coefficients_in_filtered_subgroup p Φ α 0 m (c x)) {κ δ g : ℕ}
    {a h : σ → WittVector p S} (ha : ∀ i, coefficients_in_filtered_subgroup p Φ α κ m (a i))
    (hh : ∀ i, coefficients_in_filtered_subgroup p Φ α (-(δ : ℤ)) m (h i)) (P : MvPolynomial σ Λ) (hP : P.totalDegree ≤ g) :
    coefficients_in_filtered_subgroup p Φ α ((κ * g : ℕ) : ℤ) m (eval₂ c a P) ∧
      coefficients_in_filtered_subgroup p Φ α ((κ * g : ℕ) - 2 * (δ : ℤ)) m
        (eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i) := by
  simp only [← witt_vector_filtration_membership_iff (p := p) hΦ] at *
  exact taylor_remainder_filtration_bound c _ κ δ g a h P (witt_vector_filtration_monotone hΦ) hc
    (fun i => ⟨ha i, hh i⟩) hP

end Ball

section diophantine_approximation_main_results

variable {R : Type} [CommRing R] [Algebra K R] {s H m g : ℕ} {Φ : number_field_height_closure.filtered_ring K R s
    H} {y : R}
  {ξ : Fin s → R}

private theorem coefficient_filtration_bound_substitution_coefficient_estimates [CharP (number_field_height_closure.mv_polynomial_indexed R s m) p] (E :
    number_field_height_closure.implicit_function_data_number_field_height_closure p K Φ g y ξ) {α : ℕ}
    (hα : 8 * g ≤ α) {Ψ : step_function_structure_entropy_decomposition_determinant (number_field_height_closure.mv_polynomial_indexed R s m)} (hΨ : Monotone Ψ.F)
    (h_filter_map : ∀ (D : ℕ) r, r ∈ Φ.space D → C r ∈ Ψ.F D)
    (psi_x_eq_phi : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - degree_weight_function_witt_verschiebung_filtration g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    {j : ℕ} (hj : j < m)
    (ih : ∀ k < j, witt_vector_term p m E k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (number_field_height_closure.eval_witt_vector_poly p K (witt_vector_lift_option p m y ξ j (witt_vector_term p m E)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  set z := witt_vector_lift_option p m y ξ j (witt_vector_term p m E)
  set a : Option (Fin s) → WittVector p (number_field_height_closure.mv_polynomial_indexed R s m) :=
    fun o => WittVector.teichmuller p ((z o).coeff 0) with a_norm_sq
  set h : Option (Fin s) → WittVector p (number_field_height_closure.mv_polynomial_indexed R s m) :=
    fun o => witt_vector_cons p 0 (fun k => (z o).coeff (k + 1)) with h_witt_eq
  have hz : z = a + h := funext fun o => (witt_vector_decomposition_substitution_coefficient_estimates (z o)).symm
  have norm_nonneg_z : ∀ o, (z o).coeff 0 = C (o.elim y ξ) := by rintro (_ | i) <;> rfl
  have hα' : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  set τ : ℤ := (α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)
  have hle : ∀ x : ℤ, x ≤ α * (j + 1) - 5 * g → x * (p : ℤ) ^ (j + 1) ≤ τ :=
    fun x hx => mul_le_mul_of_nonneg_right hx (by positivity)
  have hjm : j + 1 ≤ m := hj
  have hc : ∀ α' x, coefficients_in_filtered_subgroup p Ψ α' 0 m (card_le_pow_self p K (number_field_height_closure.mv_polynomial_indexed R s m) x) := by
    intro α' x k _
    rw [card_le_pow_self, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    exact hΨ (by positivity) (h_filter_map 0 _ (algebraMap_mem_space_zero Φ _))
  have ha : ∀ α' o, coefficients_in_filtered_subgroup p Ψ α' ((1 : ℕ) : ℤ) m (a o) := by
    rintro α' o (_ | k) _
    · simp only [a_norm_sq, WittVector.teichmuller_coeff_zero, norm_nonneg_z]
      have : o.elim y ξ ∈ Φ.space 1 := by rcases o with _ | i; exacts [E.mem.1, E.mem.2.1 i]
      simpa using h_filter_map 1 _ this
    · rw [a_norm_sq, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]; exact zero_mem _
  have hh : ∀ o, coefficients_in_filtered_subgroup p Ψ α (-((3 * g : ℕ) : ℤ)) m (h o) := by
    rintro o (_ | k) hk
    · exact zero_mem _
    rw [h_witt_eq, witt_vector_coeff_succ_substitution_coefficient_estimates]
    rcases o with _ | i
    · change truncate_sequence_witt_vector_filtration_3 j (witt_vector_term p m E) k ∈ _
      by_cases hkj : k < j
      · rw [truncate_sequence_witt_vector_filtration_3, ite_eq_left hkj]; exact hΨ (le_of_eq (by push_cast; ring)) (ih k hkj)
      · rw [truncate_sequence_witt_vector_filtration_3, ite_eq_right hkj]; exact zero_mem _
    · change truncate_sequence_witt_vector_filtration_3 j (teichmuller_variable m R i) k ∈ _
      by_cases hkj : k < j
      · rw [truncate_sequence_witt_vector_filtration_3, ite_eq_left hkj, teichmuller_variable, dite_eq_left (by omega)]
        refine hΨ ?_ (psi_x_eq_phi (i, ⟨k, by omega⟩))
        have : (3 * g : ℤ) ≤ degree_weight_function_witt_verschiebung_filtration g E.i₀ i := by
          unfold degree_weight_function_witt_verschiebung_filtration; split_ifs <;> push_cast <;> omega
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · rw [truncate_sequence_witt_vector_filtration_3, ite_eq_right hkj]; exact zero_mem _
  have h_coeff_vanishes : ∀ o, (h o).coeff (j + 1) = 0 := by
    rintro (_ | i) <;> simp [h_witt_eq, witt_vector_coeff_succ_substitution_coefficient_estimates, z, witt_vector_lift_option, truncate_sequence_witt_vector_filtration_3]
  have h_deg_le : E.P.totalDegree ≤ g := E.total_degree_lt.le
  have total_coeff_degree : ∀ o, (pderiv o E.P).totalDegree ≤ g :=
    fun o => (pderiv_total_degree_le_coeff_nat_abs_norm o E.P).trans h_deg_le
  have hI : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g →
      coeff_in_filter_scaled Ψ (g : ℤ) m (number_field_height_closure.eval_witt_vector_poly p K a Q) := by
    intro Q hQ k hk
    have := (witt_vector_eval2_filtration hΨ (α := 0) (card_le_pow_self p K (number_field_height_closure.mv_polynomial_indexed R s m)) (hc 0) (κ := 1)
        (δ := 0)
      (h := 0) (ha 0) (fun _ => coefficients_in_filtered_subgroup.zero_2) Q hQ).1 k hk
    simpa [number_field_height_closure.eval_witt_vector_poly] using this
  have h_coeff_zero_2 : (number_field_height_closure.eval_witt_vector_poly p K a E.P).coeff 0 = 0 := by
    rw [witt_vector_eval_coeff_zero_substitution_coefficient_estimates (IsScalarTower.toAlgHom K R (number_field_height_closure.mv_polynomial_indexed R s m)) a
        (fun o => o.elim y ξ)
      (fun o => by simp [a_norm_sq, norm_nonneg_z, MvPolynomial.algebraMap_eq]) E.P, E.specialization_transfer_root, map_zero]
  have hPa : coefficients_in_filtered_subgroup p Ψ α ((g : ℤ) - α) m (number_field_height_closure.eval_witt_vector_poly p K a E.P) :=
    coefficients_in_filtered_subgroup.strong_filtration_zero_coeff_implies_shift_down hΨ (hI _ h_deg_le) h_coeff_zero_2
  set b : Option (Fin s) → WittVector p (number_field_height_closure.mv_polynomial_indexed R s m) :=
      fun o => number_field_height_closure.eval_witt_vector_poly p K a (pderiv o E.P)
  set tb : Option (Fin s) → WittVector p (number_field_height_closure.mv_polynomial_indexed R s m) :=
    fun o => WittVector.teichmuller p ((b o).coeff 0) with h_teichmuller
  set vb : Option (Fin s) → WittVector p (number_field_height_closure.mv_polynomial_indexed R s m) :=
    fun o => witt_vector_cons p 0 (fun k => (b o).coeff (k + 1)) with h_witt_def
  have product_valuation_bound_relation_valuation_construction : ∀ o, coefficients_in_filtered_subgroup p Ψ α (g : ℤ) m (tb o) := by
    refine fun o => coefficients_in_filtered_subgroup.strong_filtration_implies_shifted_filtration hΨ ?_
    rintro (_ | k) hk
    · simpa [h_teichmuller] using hI _ (total_coeff_degree o) 0 (Nat.zero_le _)
    · rw [h_teichmuller, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]; exact zero_mem _
  have hvb : ∀ o, coefficients_in_filtered_subgroup p Ψ α ((g : ℤ) - α) m (vb o) := by
    refine fun o => coefficients_in_filtered_subgroup.strong_filtration_zero_coeff_implies_shift_down hΨ ?_ (witt_vector_coeff_zero_substitution_coefficient_estimates _ _)
    rintro (_ | k) hk
    · rw [h_witt_def, witt_vector_coeff_zero_substitution_coefficient_estimates]; exact zero_mem _
    · rw [h_witt_def, witt_vector_coeff_succ_substitution_coefficient_estimates]; exact hI _ (total_coeff_degree o) (k + 1) hk
  set rem := eval₂ (card_le_pow_self p K (number_field_height_closure.mv_polynomial_indexed R s m)) (a + h) E.P - eval₂ (card_le_pow_self p K
      (number_field_height_closure.mv_polynomial_indexed R s m)) a E.P -
    ∑ o, eval₂ (card_le_pow_self p K (number_field_height_closure.mv_polynomial_indexed R s m)) a (pderiv o E.P) * h o
  have hR : coefficients_in_filtered_subgroup p Ψ α ((1 * g : ℕ) - 2 * ((3 * g : ℕ) : ℤ)) m rem :=
    (witt_vector_eval2_filtration hΨ (card_le_pow_self p K (number_field_height_closure.mv_polynomial_indexed R s m)) (hc α) (ha α) hh E.P h_deg_le).2
  have hsplit : number_field_height_closure.eval_witt_vector_poly p K z E.P = number_field_height_closure.eval_witt_vector_poly p K a E.P + ∑ o, tb o * h o + ∑ o,
      vb o * h o + rem := by
    have e : ∀ o, eval₂ (card_le_pow_self p K (number_field_height_closure.mv_polynomial_indexed R s m)) a (pderiv o E.P) * h o = tb o * h
        o + vb o * h o :=
      fun o => by rw [← add_mul]; exact congrArg (· * h o) (witt_vector_decomposition_substitution_coefficient_estimates (b o)).symm
    simp only [rem, e, Finset.sum_add_distrib, hz, number_field_height_closure.eval_witt_vector_poly]
    abel
  have h2 : coefficients_in_filtered_subgroup p Ψ α ((g : ℤ) + -((3 * g : ℕ) : ℤ)) m (∑ o, tb o * h o) :=
    coefficients_in_filtered_subgroup.finsum_x hΨ fun o _ => (product_valuation_bound_relation_valuation_construction o).mul hΨ (hh o)
  have h3 : coefficients_in_filtered_subgroup p Ψ α ((g : ℤ) - α + -((3 * g : ℕ) : ℤ)) m (∑ o, vb o * h o) :=
    coefficients_in_filtered_subgroup.finsum_x hΨ fun o _ => (hvb o).mul hΨ (hh o)
  have c2 : (∑ o, tb o * h o).coeff (j + 1) ∈ Ψ.F τ := by
    refine witt_vector_sum_coeff_filter hΨ _ _ hjm (fun o _ => (product_valuation_bound_relation_valuation_construction o).mul hΨ (hh o)) (fun o _ => ?_)
      (hle _ (by push_cast; linarith))
    rw [h_teichmuller, teichmuller_times_witt_coeff, h_coeff_vanishes, mul_zero]; exact zero_mem _
  have matrix_divisibility_implies_subspace_preservation : (∑ o, vb o * h o).coeff (j + 1) ∈ Ψ.F τ :=
    hΨ (hle _ (by push_cast; linarith)) (h3 (j + 1) hjm)
  rw [hsplit]
  have := witt_vector_sum_coeff_filter hΨ (Finset.univ : Finset (Fin 4))
    ![number_field_height_closure.eval_witt_vector_poly p K a E.P, ∑ o, tb o * h o, ∑ o, vb o * h o, rem] (γ := (g : ℤ)) hjm
    (by
      intro i _
      fin_cases i
      · exact hPa.mono hΨ (by linarith)
      · exact h2.mono hΨ (by push_cast; linarith)
      · exact h3.mono hΨ (by push_cast; linarith)
      · exact hR.mono hΨ (by push_cast; linarith))
    (by
      intro i _
      fin_cases i
      · exact hΨ (hle _ (by push_cast; linarith)) (hPa (j + 1) hjm)
      · exact c2
      · exact matrix_divisibility_implies_subspace_preservation
      · exact hΨ (hle _ (by push_cast; linarith)) (hR (j + 1) hjm))
    (hle _ (by push_cast; linarith))
  simpa [Fin.sum_univ_four, add_assoc] using this

private theorem filtration_membership_bound [CharP (number_field_height_closure.mv_polynomial_indexed R s m) p] (E : number_field_height_closure.implicit_function_data_number_field_height_closure p K
    Φ g y ξ) {α : ℕ}
    (hα : 8 * g ≤ α) {Ψ : step_function_structure_entropy_decomposition_determinant (number_field_height_closure.mv_polynomial_indexed R s m)} (hΨ : Monotone Ψ.F)
    (h_filter_map : ∀ (D : ℕ) r, r ∈ Φ.space D → C r ∈ Ψ.F D)
    (psi_x_eq_phi : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - degree_weight_function_witt_verschiebung_filtration g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (hg : 0 < g) (j : ℕ) (hj : j < m) :
    C (E.implicit_function_jacobian_none ^ p ^ (j + 1)) * witt_vector_term p m E j ∈
        Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) ∧
      witt_vector_term p m E j ∈ Ψ.F ((α * (j + 1) - 3 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hT := coefficient_filtration_bound_substitution_coefficient_estimates E hα hΨ h_filter_map psi_x_eq_phi hj fun k hk => (IH k hk (by omega)).2
  have group_action_jet_smoothness : ∀ o, partial_derivative_eval_substitution_coefficient_estimates p E o ∈ Φ.space (g - 1) := fun o =>
    Φ.mono (by have := pderiv_total_degree_le_coeff_nat_abs_norm o E.P; have := E.total_degree_lt; omega)
      (aeval_mem_space_totalDegree Φ p (by rintro (_ | i); exacts [E.mem.1, E.mem.2.1 i]) _)
  have hw : -E.u' ∈ Φ.space 1 := neg_mem E.mem.2.2.2
  have h_mul_vec_zero : E.implicit_function_jacobian_none * E.u = -E.u' := by
    have := E.eval_witt_eq_one
    simp only [number_field_height_closure.implicit_function_data_number_field_height_closure.implicit_function_jacobian_none]
    linear_combination (-E.u') * this
  set q := p ^ (j + 1) with h_def_q
  set S := ∑ i, C (partial_derivative_eval_substitution_coefficient_estimates p E (some i) ^ q) * teichmuller_variable m R i j
  set T := (number_field_height_closure.eval_witt_vector_poly p K (witt_vector_lift_option p m y ξ j (witt_vector_term p m E)) E.P).coeff (j + 1)
  have key : C (E.implicit_function_jacobian_none ^ q) * witt_vector_term p m E j = -(C ((-E.u') ^ q) * S + C ((-E.u') ^
      q) * T) := by
    rw [witt_term_self_reference, correction_term_substitution_coefficient_estimates, ← h_mul_vec_zero, mul_pow, map_mul]; ring
  have hS : C ((-E.u') ^ q) * S ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [← mul_assoc, ← map_mul, ← mul_pow, teichmuller_variable, dite_eq_left hj]
    by_cases hi : i = E.i₀
    · subst hi
      have h1 : -E.u' * partial_derivative_eval_substitution_coefficient_estimates p E (some E.i₀) = -1 := by
        have := E.val_2; simp only [partial_derivative_eval_substitution_coefficient_estimates]; linear_combination -this
      rw [h1]
      refine hΨ (le_of_eq ?_) (Ψ.mul (h_filter_map _ _ (power_in_scaled_space Φ (neg_mem Φ.one_mem) q)) (psi_x_eq_phi _))
      simp [degree_weight_function_witt_verschiebung_filtration]
    · have hC := h_filter_map _ _ (power_in_scaled_space Φ
        (Φ.mono (show 1 + (g - 1) ≤ 4 * g by omega) (Φ.mul_mem hw (group_action_jet_smoothness (some i)))) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC (psi_x_eq_phi _))
      simp only [degree_weight_function_witt_verschiebung_filtration, ite_eq_right hi, h_def_q]; push_cast; ring
  have h_mem_filter : C ((-E.u') ^ q) * T ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    refine hΨ ?_ (Ψ.mul (h_filter_map _ _ (power_in_scaled_space Φ hw q)) hT)
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    rw [h_def_q]; push_cast; nlinarith
  have h1 : C (E.implicit_function_jacobian_none ^ q) * witt_vector_term p m E j ∈
      Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [key]; exact neg_mem (add_mem hS h_mem_filter)
  refine ⟨h1, ?_⟩
  have e : witt_vector_term p m E j = C (E.implicit_function_jacobian_i0 ^ q) * (C (E.implicit_function_jacobian_none ^ q) * witt_vector_term p
      m E j) := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, components_product_eq_one, one_pow, map_one, one_mul]
  rw [e]
  refine hΨ (le_of_eq ?_) (Ψ.mul (h_filter_map _ _ (power_in_scaled_space Φ (left_component_mem_space E hg) q)) h1)
  rw [h_def_q]; push_cast; ring

end diophantine_approximation_main_results

theorem existence_of_witt_coefficient_lift {s g H m : ℕ} {R : Type} [CommRing R] [Algebra K R] {Φ :
    number_field_height_closure.filtered_ring K R s H}
    {y : R} {ξ : Fin s → R} (E : number_field_height_closure.implicit_function_data_number_field_height_closure p K Φ g y ξ) (hg : 0 < g) :
    ∃ η : Fin m → number_field_height_closure.mv_polynomial_indexed R s m,
      (∀ α ≥ 8 * g, ∀ j : Fin m, polynomial_support_condition p K Φ g α E.i₀
        ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
        (C (E.implicit_function_jacobian_none ^ p ^ ((j : ℕ) + 1)) * η j)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A)
        (x : Fin s → WittVector p A), Y.coeff 0 = f y → (∀ i, (x i).coeff 0 = f (ξ i)) →
        (∀ j ≤ m, (number_field_height_closure.eval_witt_vector_poly p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) →
        ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) =
          eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η j) := by
  refine ⟨fun j => witt_vector_term p m E j, fun α hα j => ?_, fun A _ _ f Y x hY hx hP j =>
    coeff_beyond_zero_via_eval E f Y x hY hx hP (j + 1) j.isLt j (Nat.lt_succ_self _)⟩
  rw [← graded_ideal_membership_iff]
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (number_field_height_closure.mv_polynomial_indexed R s m) :=
      ⟨fun a b => by ext; exact Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (C _ * _) 0]
    exact zero_mem _
  have : CharP (number_field_height_closure.mv_polynomial_indexed R s m) p := charP_of_injective_algebraMap' K p
  exact (filtration_membership_bound E hα (graded_ideal_monotone Φ m g α E.i₀) (constant_in_graded_degree Φ m g α E.i₀)
    (variable_in_graded_degree Φ m g α E.i₀) hg j j.isLt).1

end multivariate_polynomial_homogeneous.substitution_coefficient_estimates
