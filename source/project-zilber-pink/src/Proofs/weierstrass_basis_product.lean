import Mathlib
import Proofs.weierstrass_approximation_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.weight_ideal_weierstrass_approximation

open MvPowerSeries elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_lattice_differentiation

noncomputable section

def basis_element_weight_ideal_weierstrass_approximation (i : Fin 4) (k : ℕ) : hermitian_complex_structure :=
  if k % 2 = 0 then a2_2 i ^ (k / 2) else a2_2 i ^ ((k - 3) / 2) * x_var_high i

def truncated_composition_in_kernel (J : Finset (Fin 4)) (K : ℕ) (n : ↥J → Fin (K + 1)) : hermitian_complex_structure := ∏ i : ↥J, basis_element_weight_ideal_weierstrass_approximation i (n i)

theorem equals_product_basis (J : Finset (Fin 4)) (K : ℕ) (a b : Fin 4 → ℕ) (h : weight_support_condition_weight_ideal_weierstrass_approximation J K a b)
    (hb : ∀ i, b i ≤ 1) :
    monomial_two_var a b = truncated_composition_in_kernel J K (fun i => ⟨2 * a i + 3 * b i, Nat.lt_succ_of_le (h.2 i)⟩) := by
  rw [monomial_two_var, truncated_composition_in_kernel, Finset.prod_coe_sort J (fun i => basis_element_weight_ideal_weierstrass_approximation i (2 * a i + 3 * b i))]
  symm
  rw [Finset.prod_subset (Finset.subset_univ J)]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [basis_element_weight_ideal_weierstrass_approximation]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb i) with h0 | h1
    · rw [h0]
      have : (2 * a i + 3 * 0) % 2 = 0 := by omega
      rw [if_pos this, show (2 * a i + 3 * 0) / 2 = a i by omega]
      simp
    · rw [h1]
      have : ¬ (2 * a i + 3 * 1) % 2 = 0 := by omega
      rw [if_neg this, show (2 * a i + 3 * 1 - 3) / 2 = a i by omega, pow_one]
  · intro i _ hi
    rw [(h.1 i hi).1, (h.1 i hi).2]
    simp [basis_element_weight_ideal_weierstrass_approximation]

theorem lattice_fourier_coefficient_degree_bound {l : ℂ} (Λ : lattice_relation_data l) (i : Fin 4) : (Λ.A_factorial_bound i).natDegree < 4 := by
  have := weierstrass_polynomial_degree_le_3 (Λ.fromBlocks_2 i) (a_le_t_minus_invR_times_J_t_eq_one l)
  rw [lattice_relation_data.A_factorial_bound]
  omega

theorem reduce {l : ℂ} (Λ : lattice_relation_data l) (J : Finset (Fin 4)) (K : ℕ) {V : Type} [AddCommGroup V]
    [Module ℂ V] (Ψ : hermitian_complex_structure →ₗ[ℂ] V)
    (hΨ : ∀ q, ∀ i ∈ J, Ψ (q * (x_var_high i ^ 2 - Polynomial.aeval (a2_2 i) (Λ.A_factorial_bound i))) = 0) :
    ∀ a b, weight_support_condition_weight_ideal_weierstrass_approximation J K a b → Ψ (monomial_two_var a b) ∈ Submodule.span ℂ (Set.range fun n => Ψ (truncated_composition_in_kernel J K n)) := by
  classical
  have main : ∀ N, ∀ a b, ∑ i, b i = N → weight_support_condition_weight_ideal_weierstrass_approximation J K a b →
      Ψ (monomial_two_var a b) ∈ Submodule.span ℂ (Set.range fun n => Ψ (truncated_composition_in_kernel J K n)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a b hN h
      by_cases hb : ∀ i, b i ≤ 1
      · rw [equals_product_basis J K a b h hb]
        exact Submodule.subset_span ⟨_, rfl⟩
      · push Not at hb
        obtain ⟨i, hi⟩ := hb
        have h_not_mem : i ∈ J := by
          by_contra hn
          have := (h.1 i hn).2
          omega
        set b' : Fin 4 → ℕ := Function.update b i (b i - 2) with hb'
        have h_place_height : b = b' + Pi.single i 2 := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp [hb']
            omega
          · simp [hb', hj]
        have hsum : ∑ j, b j = ∑ j, b' j + 2 := by
          rw [h_place_height]
          simp only [Pi.add_apply]
          rw [Finset.sum_add_distrib]
          simp
        have h_nat_degree_bound_3 : monomial_two_var a b = monomial_two_var a b' * x_var_high i ^ 2 := by
          rw [h_place_height, show a = a + 0 by simp, monomial_prod_mul, ← Pi.single_zero i, monomial_prod_single]
          simp
        have main_conjunction_third_group_holds : ∀ k : ℕ, k ≤ 3 → Ψ (monomial_two_var (a + Pi.single i k) b') ∈
            Submodule.span ℂ (Set.range fun n => Ψ (truncated_composition_in_kernel J K n)) := by
          intro k hk
          refine ih (∑ j, b' j) (by omega) _ _ rfl ⟨fun j hj => ?_, fun j => ?_⟩
          · have hji : j ≠ i := fun e => hj (e ▸ h_not_mem)
            simp [hb', hji, (h.1 j hj).1, (h.1 j hj).2]
          · have := h.2 j
            by_cases hj : j = i
            · subst hj
              simp [hb']
              omega
            · simp [hb', hj]
              omega
        have h_separation_4 := hΨ (monomial_two_var a b') i h_not_mem
        rw [mul_sub, map_sub, sub_eq_zero] at h_separation_4
        rw [h_nat_degree_bound_3, h_separation_4, Polynomial.aeval_eq_sum_range' (lattice_fourier_coefficient_degree_bound Λ i), Finset.mul_sum,
          map_sum]
        refine Submodule.sum_mem _ fun k hk => ?_
        have k_at_least_three : k ≤ 3 := by
          have := Finset.mem_range.mp hk
          omega
        rw [mul_smul_comm, map_smul]
        refine Submodule.smul_mem _ _ ?_
        have : monomial_two_var a b' * a2_2 i ^ k = monomial_two_var (a + Pi.single i k) b' := by
          rw [show b' = b' + 0 by simp, monomial_prod_mul, ← Pi.single_zero i, monomial_prod_single]
          simp
        rw [this]
        exact main_conjunction_third_group_holds k k_at_least_three
  intro a b h
  exact main _ a b rfl h

theorem span_finrank_bound_weight_ideal_weierstrass_approximation (J : Finset (Fin 4)) (K : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (Ψ : hermitian_complex_structure →ₗ[ℂ] V) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun n => Ψ (truncated_composition_in_kernel J K n))) ≤ (K + 1) ^ J.card := by
  have := finrank_range_le_card (R := ℂ) (fun n : ↥J → Fin (K + 1) => Ψ (truncated_composition_in_kernel J K n))
  rw [Set.finrank] at this
  simpa [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using this

def scaled_bound_weight_ideal_weierstrass_approximation (σ T' k : ℕ) {m : ℕ} (j : Fin m) : ℕ := if (j : ℕ) < σ then k * T' else k

def finsupp_of_bounded_function_weight_ideal_weierstrass_approximation {m : ℕ} (a : Fin m → ℕ) (ν : (j : Fin m) → Fin (a j)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (ν j : ℕ)

theorem finsupp_of_bounded_function_apply {m : ℕ} (a : Fin m → ℕ) (ν : (j : Fin m) → Fin (a j)) (j : Fin m) :
    finsupp_of_bounded_function_weight_ideal_weierstrass_approximation a ν j = ν j := rfl

theorem bounded_finsupp_conversion_injective {m : ℕ} (a : Fin m → ℕ) : Function.Injective (finsupp_of_bounded_function_weight_ideal_weierstrass_approximation a) := by
  intro ν ν' h
  funext j
  exact Fin.ext (by rw [← finsupp_of_bounded_function_apply, ← finsupp_of_bounded_function_apply, h])

theorem finsupp_weight_bound_weight_ideal_weierstrass_approximation (σ T' k : ℕ) {m : ℕ} (hm : m ≤ 4) (hk : 1 ≤ k) (hT : 1 ≤ T')
    (ν : (j : Fin m) → Fin (scaled_bound_weight_ideal_weierstrass_approximation σ T' k j)) :
    Finsupp.weight (wt σ T') (finsupp_of_bounded_function_weight_ideal_weierstrass_approximation (scaled_bound_weight_ideal_weierstrass_approximation σ T' k) ν) < 4 * k * T' := by
  rw [shifted_exp_indicator_formula]
  have log_height_bound_2 : ∀ j : Fin m, finsupp_of_bounded_function_weight_ideal_weierstrass_approximation (scaled_bound_weight_ideal_weierstrass_approximation σ T' k) ν j * wt σ T' j ≤ k * T' - 1 := by
    intro j
    rw [finsupp_of_bounded_function_apply]
    have hν := (ν j).isLt
    unfold scaled_bound_weight_ideal_weierstrass_approximation at hν
    unfold wt
    split_ifs at hν ⊢ with h
    · omega
    · have : (ν j : ℕ) ≤ k - 1 := by omega
      calc (ν j : ℕ) * T' ≤ (k - 1) * T' := Nat.mul_le_mul_right _ this
        _ = k * T' - T' := by rw [Nat.sub_mul, one_mul]
        _ ≤ k * T' - 1 := by omega
  have hs := Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => log_height_bound_2 j)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have h_length_bound_4 : 1 ≤ k * T' := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have : m * (k * T' - 1) ≤ 4 * (k * T' - 1) := Nat.mul_le_mul_right _ hm
  have e : 4 * k * T' = 4 * (k * T') := by ring
  rw [e]
  omega

theorem card_bounded_functions (σ T' k : ℕ) {m : ℕ} (hσ : σ ≤ m) :
    Fintype.card ((j : Fin m) → Fin (scaled_bound_weight_ideal_weierstrass_approximation σ T' k j)) = k ^ m * T' ^ σ := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  show ∏ i : Fin m, (if (i : ℕ) < σ then k * T' else k) = _
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < σ then k * T' else k) m]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hσ
  rw [Finset.prod_range_add]
  have h1 : ∏ x ∈ Finset.range σ, (if x < σ then k * T' else k) = (k * T') ^ σ := by
    rw [Finset.prod_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx), Finset.prod_const,
      Finset.card_range]
  have h2 : ∏ x ∈ Finset.range r, (if σ + x < σ then k * T' else k) = k ^ r := by
    rw [Finset.prod_congr rfl fun x _ => if_neg (by omega), Finset.prod_const, Finset.card_range]
  rw [h1, h2, mul_pow, pow_add]
  ring

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.weight_ideal_weierstrass_approximation
