import Proofs.flat_one_index_poly
import Proofs.witt_weighted_homogeneous_ideal

noncomputable section
namespace bounded_height_framework.Flat.One
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework
open bounded_height_framework.height_bound_framework.polynomial_data_structure (restricted_evaluation_sum)

namespace main_polar_statement

abbrev constant_succ (ι : Type) (m : ℕ) : ι → ℕ := fun _ => m + 1

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

theorem evaluation_composition_identity_flat_one_witt_vector_evaluation (θ : WittVector p K) (e : ℕ) (y : ι) (L U : WittVector p (computable_with_exp_bound K (constant_succ ι m)))
    (Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :
    ev K (const_fin_fun 3 (m + 1)) ![L, teichm_ller_lift p (constant_succ ι m) K y, U] (ev K (const_fin_fun 2 (m + 1)) (weighted_object_construction p K m θ e) Q) =
      ev K (const_fin_fun 2 (m + 1)) ![L, WittVector.map C θ * L + teichm_ller_lift p (constant_succ ι m) K y ^ e * U] Q := by
  set φ := ev K (const_fin_fun 3 (m + 1)) ![L, teichm_ller_lift p (constant_succ ι m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1) (WittVector.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (constant_succ ι m))
      (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K l)) = WittVector.truncate (m + 1) (![L, teichm_ller_lift p (constant_succ ι m) K y, U] l) :=
    fun l => truncate_map_ev_teichmuller (dep := const_fin_fun 3 (m + 1)) _ l
  have hC : WittVector.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (constant_succ ι m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [ev_map_commute]
  refine DFunLike.congr_fun (ev_truncate_congruence fun l => ?_) Q
  fin_cases l
  · simpa [weighted_object_construction, tree_truncation_data.map] using h 0
  · have h0 : WittVector.truncate (m + 1) (WittVector.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (constant_succ ι m))
        (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1) (WittVector.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (constant_succ ι m))
        (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (teichm_ller_lift p (constant_succ ι m) K y) := h 1
    have h2 : WittVector.truncate (m + 1) (WittVector.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (constant_succ ι m))
        (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (constant_succ ι m))
        (WittVector.map C θ * teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 0 +
          teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1 ^ e * teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + teichm_ller_lift p (constant_succ ι m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem divisibility_of_evaluation (y : ι) (L U : WittVector p (computable_with_exp_bound K (constant_succ ι m))) {N : ℕ} {s : ℝ}
    {Q : computable_with_exp_bound K (const_fin_fun 3 (m + 1))} (hQ : Q ∈ support_growth_submodule p K m s) (hs : (N : ℝ) ≤ s) :
    map_stab p (constant_succ ι m) K (X y) ^ N ∣ ev K (const_fin_fun 3 (m + 1)) ![L, teichm_ller_lift p (constant_succ ι m) K y, U] Q := by
  have hb : map_stab p (constant_succ ι m) K (X y) ^ N = (teichm_ller_lift p (constant_succ ι m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [map_stab, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (canonical_index_one_zero m) := by
    have h : s ≤ (a (canonical_index_one_zero m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (canonical_index_one_zero m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (canonical_index_one_zero m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v => ((![L, teichm_ller_lift p (constant_succ ι m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

theorem factorization_existence_flat_one_witt_vector_evaluation (θ : WittVector p K) (e : ℕ) (g : ℝ) (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (y : ι)
    (L U : WittVector p (computable_with_exp_bound K (constant_succ ι m))) (E' : tree_truncation_data p (Fin 2) (computable_with_exp_bound K (constant_succ ι m))) (N : ℕ)
    (hP : P ∈ evaluation_submodule_height_bound_framework_4 p K m θ e g) (hN : (N : ℝ) ≤ g - (e + m + 1)) :
    ∃ R, restricted_evaluation_sum p K m P ![L, WittVector.map C θ * L + teichm_ller_lift p (constant_succ ι m) K y ^ e * U] E' =
      map_stab p (constant_succ ι m) K (X y) ^ N * R := by
  have key : ∀ I ∈ (frobenius_composition p (const_fin_fun 2 (m + 1)) K P).support.filter (fun I => degree_2 p 1 I < 1),
      ∃ R : computable_with_exp_bound K (constant_succ ι m), ev K (const_fin_fun 2 (m + 1))
        ![L, WittVector.map C θ * L + teichm_ller_lift p (constant_succ ι m) K y ^ e * U] (D p K I P) =
          map_stab p (constant_succ ι m) K (X y) ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ degree_2 p 1 I := derivation_nonneg (p := p) (fun _ => zero_le_one) I
    have hQ : ev K _ (weighted_object_construction p K m θ e) (D p K I P) ∈ support_growth_submodule p K m (g - (e + m + 1) * degree_2 p 1 I) :=
      (Submodule.mem_iInf _).1 hP I
    have hN' : (N : ℝ) ≤ g - (e + m + 1) * degree_2 p 1 I := by
      have : ((e : ℝ) + m + 1) * degree_2 p 1 I ≤ (e + m + 1) := by
        have : (0 : ℝ) ≤ e + m + 1 := by positivity
        nlinarith
      linarith
    obtain ⟨R, hR⟩ := divisibility_of_evaluation y L U hQ hN'
    exact ⟨R, by rw [← evaluation_composition_identity_flat_one_witt_vector_evaluation, hR]⟩
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (frobenius_composition p (const_fin_fun 2 (m + 1)) K P).support.filter (fun I => degree_2 p 1 I < 1),
    (if hI : I ∈ (frobenius_composition p (const_fin_fun 2 (m + 1)) K P).support.filter (fun I => degree_2 p 1 I < 1) then R I hI else 0) *
      ev K (const_fin_fun 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [restricted_evaluation_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end main_polar_statement
end bounded_height_framework.Flat.One
