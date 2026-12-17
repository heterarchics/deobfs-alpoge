module
public import Proofs.basis_repr_zmod_quotient
public import Proofs.independent_family_props

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
namespace quotient_recursive_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {m : ℕ}

theorem encode_additive (v v' : O) : basis_repr_to_zmod b m (v + v') = basis_repr_to_zmod b m v + basis_repr_to_zmod b m v' := by
  funext j
  simp [basis_repr_to_zmod]

theorem quotient_map_mul_m_is_zero (w : O) : basis_repr_to_zmod b m ((m : ℤ) • w) = 0 := by
  funext j
  simp only [basis_repr_to_zmod, map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, Pi.zero_apply]

theorem coeff_reduction_divisor [NeZero m] (x : uniform_ball D m) : basis_repr_to_zmod b m (inv_apply_2 b x) = x := by
  funext j
  simp only [basis_repr_to_zmod, inv_apply_2]
  rw [Module.Basis.repr_sum_self]
  simp

theorem equal_quotient_implies_congruent {v v' : O} (h : basis_repr_to_zmod b m v = basis_repr_to_zmod b m v') :
    ∃ w : O, v = v' + (m : ℤ) • w := by
  have hd : ∀ j, (m : ℤ) ∣ b.repr v j - b.repr v' j := fun j =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h j).symm
  refine ⟨∑ j, ((b.repr v j - b.repr v' j) / m) • b j, b.repr.injective (Finsupp.ext fun j => ?_)⟩
  simp only [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Module.Basis.repr_sum_self]
  rw [Int.mul_ediv_cancel' (hd j)]
  ring

theorem coeff_mul_compat (t : O) {v v' : O} (h : basis_repr_to_zmod b m v = basis_repr_to_zmod b m v') :
    basis_repr_to_zmod b m (t * v) = basis_repr_to_zmod b m (t * v') := by
  obtain ⟨w, rfl⟩ := equal_quotient_implies_congruent b h
  rw [mul_add, mul_smul_comm, encode_additive, quotient_map_mul_m_is_zero, add_zero]

def complex_majorant_mul (t : O) (x : uniform_ball D m) : uniform_ball D m := basis_repr_to_zmod b m (t * inv_apply_2 b x)

theorem quotient_map_linear_decomposition [NeZero m] {v l t v' : O} (h : v = l + t * v') :
    basis_repr_to_zmod b m v = basis_repr_to_zmod b m l + complex_majorant_mul b t (basis_repr_to_zmod b m v') := by
  rw [h, encode_additive]
  unfold complex_majorant_mul
  rw [coeff_mul_compat b t (coeff_reduction_divisor b (basis_repr_to_zmod b m v')).symm]

theorem measure_union_bound_quotient_recursive_approximation {ι : Type} (s : Finset ι) (A : ι → saturation_set → Prop) :
    probability_x (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, probability_x (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, modular_update_probability.prob_of_false (fun ω h => by simp at h)]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine le_trans (modular_update_probability.measure_subadditivity_union (B := A i) (C := fun ω => ∃ i ∈ s, A i ω) ?_) (by linarith)
    intro ω h1 h2 h3
    obtain ⟨i', hi', h⟩ := h3
    rcases Finset.mem_insert.mp hi' with rfl | hi'
    · exact h1 h
    · exact h2 ⟨i', hi', h⟩

variable (n k : ℕ) (a : ℕ → O)

def backward_recurrence (g : ℕ → uniform_ball D m) : ℕ → uniform_ball D m
  | 0 => g n
  | d + 1 => if k < n - (d + 1) then g (n - (d + 1)) + complex_majorant_mul b (a (n - (d + 1))) (backward_recurrence g d)
      else g (n - (d + 1))

def shifted_recursive_eval (g : ℕ → uniform_ball D m) (j : ℕ) : uniform_ball D m := backward_recurrence b n k a g (n - j)

theorem recursive_eval_at_n (g : ℕ → uniform_ball D m) : shifted_recursive_eval b n k a g n = g n := by
  simp [shifted_recursive_eval, backward_recurrence]

theorem recursive_eval_active_step (g : ℕ → uniform_ball D m) {j : ℕ} (hkj : k < j) (hjn : j < n) :
    shifted_recursive_eval b n k a g j = g j + complex_majorant_mul b (a j) (shifted_recursive_eval b n k a g (j + 1)) := by
  have e1 : n - j = n - (j + 1) + 1 := by omega
  have e2 : n - (n - (j + 1) + 1) = j := by omega
  rw [shifted_recursive_eval, e1, backward_recurrence, e2, ite_eq_left hkj]
  rfl

theorem recursive_eval_inactive_step (g : ℕ → uniform_ball D m) {j : ℕ} (hkj : ¬ k < j) (hjn : j < n) : shifted_recursive_eval b n k a g j = g j := by
  have e1 : n - j = n - (j + 1) + 1 := by omega
  have e2 : n - (n - (j + 1) + 1) = j := by omega
  rw [shifted_recursive_eval, e1, backward_recurrence, e2, ite_eq_right hkj]

def fin_to_nat_extend (g : Fin (n + 1) → uniform_ball D m) (j : ℕ) : uniform_ball D m := if h : j < n + 1 then g ⟨j, h⟩ else 0

theorem fin_to_nat_extend_correct (g : Fin (n + 1) → uniform_ball D m) {j : ℕ} (hj : j < n + 1) : fin_to_nat_extend n g j = g ⟨j, hj⟩ := by
  simp [fin_to_nat_extend, hj]

def three_way_shifted_sum (g : Fin (n + 1) → uniform_ball D m) : Fin (n + 1) → uniform_ball D m := fun j => shifted_recursive_eval b n k a (fin_to_nat_extend n g) j

def inverse_of_extend (e : Fin (n + 1) → uniform_ball D m) : Fin (n + 1) → uniform_ball D m := fun j =>
  if k < (j : ℕ) ∧ (j : ℕ) < n then e j - complex_majorant_mul b (a j) (fin_to_nat_extend n e (j + 1)) else e j

theorem extend_inverse_roundtrip (g : Fin (n + 1) → uniform_ball D m) : inverse_of_extend b n k a (three_way_shifted_sum b n k a g) = g := by
  funext ⟨j, hj⟩
  simp only [inverse_of_extend, three_way_shifted_sum, Fin.val_mk]
  split_ifs with h
  · have h1 : fin_to_nat_extend n (three_way_shifted_sum b n k a g) (j + 1) = shifted_recursive_eval b n k a (fin_to_nat_extend n g) (j + 1) := by
      rw [fin_to_nat_extend_correct n _ (show j + 1 < n + 1 by omega)]
      rfl
    rw [h1, recursive_eval_active_step b n k a _ h.1 h.2, fin_to_nat_extend_correct n g hj, add_sub_cancel_right]
  · by_cases hjn : j < n
    · rw [recursive_eval_inactive_step b n k a _ (fun hk => h ⟨hk, hjn⟩) hjn, fin_to_nat_extend_correct n g hj]
    · obtain rfl : j = n := by omega
      rw [recursive_eval_at_n, fin_to_nat_extend_correct _    g hj]

theorem recursive_map_injective : Function.Injective (three_way_shifted_sum b n k a (m := m)) :=
  Function.LeftInverse.injective (extend_inverse_roundtrip b n k a)

def recursive_map_equiv [NeZero m] : (Fin (n + 1) → uniform_ball D m) ≃ (Fin (n + 1) → uniform_ball D m) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (recursive_map_injective b n k a))

theorem main_approximation_bound_quotient_recursive_approximation [NeZero m] (hk : k ≤ n) (ℓ H : ℕ → saturation_set → O) {F : saturation_set → (Fin (n + 1) → uniform_ball D m)}
    (hF : proper_analytic_action_data F) (ε : Fin (n + 1) → ℝ)
    (factorization_eq_2 : ∀ j : Fin (n + 1), probability_x (fun ω => F ω j ≠ basis_repr_to_zmod b m (ℓ j ω)) ≤ ε j) {w : ℝ} (hw : 0 ≤ w)
    (diag_conjugator_low_eigenvalue : ∀ j < k, H j = ℓ j) (htop : k < n → H n = ℓ n)
    (hchain : ∀ j, k < j → j < n → probability_x (fun ω => H j ω ≠ ℓ j ω + a j * H (j + 1) ω) ≤ w) :
    ∃ E : saturation_set → (Fin (n + 1) → uniform_ball D m), proper_analytic_action_data E ∧
      probability_x (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ basis_repr_to_zmod b m (H j ω)) ≤ ∑ j, ε j + n * w := by
  refine ⟨fun ω => recursive_map_equiv b n k a (F ω), independent_family_measure.equiv_preserves_valid_config hF _, ?_⟩
  have key : ∀ ω, (∀ j : Fin (n + 1), F ω j = basis_repr_to_zmod b m (ℓ j ω)) →
      (∀ j ∈ Finset.Ioo k n, H j ω = ℓ j ω + a j * H (j + 1) ω) →
      ∀ d j, n - j = d → j < n + 1 → j ≠ k → shifted_recursive_eval b n k a (fin_to_nat_extend n (F ω)) j = basis_repr_to_zmod b m (H j ω) := by
    intro ω hF' hC d
    induction d with
    | zero =>
      intro j hd hj hjk
      have main_result_q_submodule_and_formal_series : k < n := by omega
      rw [show j = n by omega, recursive_eval_at_n, htop main_result_q_submodule_and_formal_series, fin_to_nat_extend_correct n _ (Nat.lt_succ_self n)]
      exact hF' ⟨n, Nat.lt_succ_self n⟩
    | succ d ih =>
      intro j hd hj hjk
      have hjn : j < n := by omega
      have h_scaled_product_cont : fin_to_nat_extend n (F ω) j = basis_repr_to_zmod b m (ℓ j ω) := by
        rw [fin_to_nat_extend_correct n _ hj]
        exact hF' ⟨j, hj⟩
      by_cases hkj : k < j
      · rw [recursive_eval_active_step b n k a _ hkj hjn, ih (j + 1) (by omega) (by omega) (by omega), h_scaled_product_cont]
        exact (quotient_map_linear_decomposition b (hC j (Finset.mem_Ioo.mpr ⟨hkj, hjn⟩))).symm
      · rw [recursive_eval_inactive_step b n k a _ hkj hjn, h_scaled_product_cont, diag_conjugator_low_eigenvalue j (by omega)]
  have hsub : ∀ ω, (∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ recursive_map_equiv b n k a (F ω) j ≠ basis_repr_to_zmod b m (H j ω)) →
      (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), F ω j ≠ basis_repr_to_zmod b m (ℓ j ω)) ∨
        (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a j * H (j + 1) ω) := by
    rintro ω ⟨j, hjk, kernel_nonzero⟩
    by_contra hc
    push_neg at hc
    exact kernel_nonzero (key ω (fun j => hc.1 j (Finset.mem_univ _)) hc.2 _ j rfl j.2 hjk)
  refine le_trans (modular_update_probability.density_monotone_equidistribution_zeta_properties_3 hsub) (le_trans (modular_update_probability.measure_subadditivity_union (fun ω h1 h2 h => h.elim h1 h2)) ?_)
  refine add_le_add ?_ ?_
  · exact le_trans (measure_union_bound_quotient_recursive_approximation Finset.univ (fun j ω => F ω j ≠ basis_repr_to_zmod b m (ℓ j ω)))
      (Finset.sum_le_sum fun j _ => factorization_eq_2 j)
  · refine le_trans (measure_union_bound_quotient_recursive_approximation (Finset.Ioo k n) (fun j ω => H j ω ≠ ℓ j ω + a j * H (j + 1) ω))
      (le_trans (Finset.sum_le_sum fun j hj =>
        hchain j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2) ?_)
    rw [Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul]
    gcongr
    exact_mod_cast (by omega : n - k - 1 ≤ n)

end quotient_recursive_approximation
end additive_combinatorics_sieve.Field
