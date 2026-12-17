import Proofs.witt_vector_filtration_eval
import Proofs.valuation_rigidity_diophantine
import Proofs.monotone_bounded_height
import Proofs.witt_vector_valuation_3

section

noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc.field_structure_field_extension_transfer
open Polynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization

def teichmuller_congruence_property (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
      (u : S),
    g.natDegree ≤ G → (∀ k, coeff_bound_witt_vector_valuation_filtration_2 p K n x c (g.coeff k)) → g.eval θ = 0 →
        u * ((derivative g).eval θ).coeff 0 = 1 →
    coeff_bound_witt_vector_valuation_filtration_2 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
        coeff_bound_witt_vector_valuation_filtration_2 p K n x c (WittVector.teichmuller p u) →
    coeff_bound_witt_vector_valuation_filtration_2 p K n x c' θ

theorem teichmuller_bound_exists (hs : valuation_axioms_witt_vector_valuation_filtration_2) (G c n : ℕ) : teichmuller_congruence_property G c n (recursive_bound_sequence_witt_vector_valuation_filtration_2 G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg bounded_integral_power_and_root hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, h_fourth_2, -, int, obtain_mul_i, mulI, -⟩ := hs p K n η S x
  have h_poly_combination_mono : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → coeff_bound_witt_vector_valuation_filtration_2 p K n x a z →
      coeff_bound_witt_vector_valuation_filtration_2 p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have h_poly_comb_prop_2 : ∀ a : ℕ, coeff_bound_witt_vector_valuation_filtration_2 p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have poly_comb_height_val : ∀ {a : ℕ} {z : WittVector p S}, coeff_bound_witt_vector_valuation_filtration_2 p K n x a z → ∀ m : ℕ,
      coeff_bound_witt_vector_valuation_filtration_2 p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have jacobian_compat : ∀ {a : ℝ} {y : S}, y ∈ witt_vector_weight_submodule p K n x a → ∀ m : ℕ,
      y ^ m ∈ witt_vector_weight_submodule p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact h_fourth_2 _ _ _ _ ih hy
  have h_poly_comb_heights_6 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S),
      (∀ k ∈ s, coeff_bound_witt_vector_valuation_filtration_2 p K n x C (f k)) →
      coeff_bound_witt_vector_valuation_filtration_2 p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (coeff_bound_witt_vector_valuation_filtration_2 p K n x C) (fun a b ha hb => (obtain_mul_i C a b ha hb).1)
        (h_poly_comb_prop_2 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ witt_vector_weight_submodule p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := jacobian_compat h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ witt_vector_weight_submodule p K n x
      (recursive_bound_sequence_witt_vector_valuation_filtration_2 G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show recursive_bound_sequence_witt_vector_valuation_filtration_2 G c 0 = c from rfl]
      exact h1
    | succ i =>
      have h_theta_2 : coeff_bound_witt_vector_valuation_filtration_2 p K n x (recursive_bound_sequence_witt_vector_valuation_filtration_2 G c i) (trunc_lt θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [trunc_lt, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast recursive_bound_sequence_monotone G c (show l ≤ i by omega))
              (ih l hli hl)
        · simp only [trunc_lt, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have homogeneous_form_eval_diophantine_approximation_main_2 : coeff_bound_witt_vector_valuation_filtration_2 p K n x (c + G * recursive_bound_sequence_witt_vector_valuation_filtration_2 G c i : ℕ) (g.eval (trunc_lt θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine h_poly_comb_heights_6 _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact h_poly_combination_mono (by gcongr) (mulI _ _ _ _ (hg k) (poly_comb_height_val h_theta_2 k))
      have fiber_product_construction := witt_poly_eval_coeff_j_formula (j := i + 1) g θ (by omega)
      rw [bounded_integral_power_and_root] at fiber_product_construction
      simp only [WittVector.zero_coeff] at fiber_product_construction
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have h_coeff_eq_neg : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (trunc_lt θ (i + 1))).coeff
          (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * fiber_product_construction.symm - θ.coeff (i + 1) * hD
      rw [h_coeff_eq_neg]
      refine Submodule.neg_mem _ ?_
      have hm := h_fourth_2 _ _ _ _ (hu0 (i + 1) hj) (homogeneous_form_eval_diophantine_approximation_main_2 (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * recursive_bound_sequence_witt_vector_valuation_filtration_2 G c i) ≤ recursive_bound_sequence_witt_vector_valuation_filtration_2 G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * recursive_bound_sequence_witt_vector_valuation_filtration_2 G c i
        nlinarith [Nat.zero_le (recursive_bound_sequence_witt_vector_valuation_filtration_2 G c i)]
      calc _ = ((c + (c + G * recursive_bound_sequence_witt_vector_valuation_filtration_2 G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by
            push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast recursive_bound_sequence_monotone G c hj.le) (main j hj)

end bounded_height_framework.height_bound_implications.Loc.field_structure_field_extension_transfer
