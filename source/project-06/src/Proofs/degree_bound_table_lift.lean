module
public import Proofs.teichmuller_lift_construction
public import Proofs.eval2_localization_map

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open MvPolynomial bounded_height_framework.V.height_bound_assembly
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)
open bounded_height_framework.height_bound_implications.subalgebra_extension_existence (jacobian_data_structure)

namespace degree_bound_table_construction

theorem house_approximation {σ : Type} (W : Polynomial (MvPolynomial σ ℤ)) (hW : W.Monic) (D : ℕ)
    (hD : ∀ k, (W.coeff k).totalDegree ≤ D) : ∀ (n E : ℕ) (q : Polynomial (MvPolynomial σ ℤ)), q.natDegree ≤ n →
      (∀ k, (q.coeff k).totalDegree ≤ E) → ∃ t r : Polynomial (MvPolynomial σ ℤ), q = W * t + r ∧
        r.natDegree ≤ W.natDegree ∧ ∀ k, (r.coeff k).totalDegree ≤ E + D * n := by
  intro n
  induction n with
  | zero =>
    intro E q hq hE
    exact ⟨0, q, by ring, by omega, fun k => by simpa using hE k⟩
  | succ n ih =>
    intro E q hq hE
    by_cases hm : n + 1 ≤ W.natDegree
    · exact ⟨0, q, by ring, by omega, fun k => (hE k).trans (Nat.le_add_right _ _)⟩
    set j := n + 1 - W.natDegree
    set q' := q - Polynomial.C (q.coeff (n + 1)) * (Polynomial.X ^ j * W) with hq'
    have hc : ∀ k, q'.coeff k = q.coeff k - q.coeff (n + 1) * (if j ≤ k then W.coeff (k - j) else 0) := by
      intro k
      rw [hq', Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    have total_coeff_degree : q'.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hc N]
      simp only [show j ≤ N by omega, ↓reduceIte]
      rcases Nat.lt_or_ge (n + 1) N with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < N),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : W.natDegree < N - j)]
        ring
      · have hN' : N = n + 1 := by omega
        subst hN'
        rw [show n + 1 - j = W.natDegree by omega, hW.coeff_natDegree]
        ring
    have h_k_exists : ∀ k, (q'.coeff k).totalDegree ≤ E + D := by
      intro k
      rw [hc k]
      refine (totalDegree_sub _ _).trans (max_le ((hE k).trans (Nat.le_add_right _ _)) ?_)
      refine (totalDegree_mul _ _).trans (Nat.add_le_add (hE _) ?_)
      split_ifs
      · exact hD _
      · simp
    obtain ⟨t, r, hqr, hr, hrk⟩ := ih (E + D) q' total_coeff_degree h_k_exists
    refine ⟨t + Polynomial.C (q.coeff (n + 1)) * Polynomial.X ^ j, r, ?_, hr, fun k => ?_⟩
    · linear_combination hqr - hq'
    · calc (r.coeff k).totalDegree ≤ E + D + D * n := hrk k
        _ = E + D * (n + 1) := by ring

def degree_bound_formula_degree_bound_table_construction (g : ℕ) : ℕ := g + g * (2 * g) + 1

section Frame
open localization_adjoin_root
variable {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {Λ : Type} [CommRing Λ] (c : γ → Λ)
  (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) {g : ℕ} (hg : system_size_bound g 𝓜) {I : Ideal (MvPolynomial γ ℤ)} (h_impl_prop : implicit_function_property 𝓜 I)
  (hc : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c)
include hg h_impl_prop hc

theorem sign_type_from_embedding (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    ∃ μ : Fin (𝓜.W.natDegree + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ degree_bound_formula_degree_bound_table_construction g) ∧
      aeval (fun i => localization_adjoin_root.gen c 𝓜 (𝓜.fr 𝓜.root i)) (den c 𝓜) * localization_adjoin_root.gen c 𝓜 x * root_element c 𝓜 ^ (a : ℕ) =
        ∑ b, aeval (fun i => localization_adjoin_root.gen c 𝓜 (𝓜.fr 𝓜.root i)) (μ b) * root_element c 𝓜 ^ (b : ℕ) := by
  obtain ⟨-, -, ⟨zero_le_w_mul_d, w_continuous_on⟩, slope_eq_lambda, -⟩ := hg
  have hq : (𝓜.el x * Polynomial.X ^ (a : ℕ)).natDegree ≤ 2 * g := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := (slope_eq_lambda x).1
    have h2 : (Polynomial.X ^ (a : ℕ) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)).natDegree ≤ g :=
      (Polynomial.natDegree_X_pow_le _).trans (by omega)
    omega
  have hE : ∀ k, ((𝓜.el x * Polynomial.X ^ (a : ℕ)).coeff k).totalDegree ≤ g := by
    intro k
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact ((slope_eq_lambda x).2 _).1
    · simp
  obtain ⟨t, r, hqr, hr, hrk⟩ := house_approximation 𝓜.W 𝓜.monic.1 g (fun k => (w_continuous_on k).1) (2 * g) g _ hq hE
  refine ⟨fun b => eval2_hom_sum_elim c (r.coeff b), fun b => (total_degree_nonincreasing c _).trans ?_, ?_⟩
  · exact (hrk b).trans (by unfold degree_bound_formula_degree_bound_table_construction; omega)
  · simp only [den, aeval_gen_eq_eval c 𝓜 h_impl_prop hc]
    have h1 : (𝓜.el x).eval₂ (mv_to_adjoin c 𝓜) (root_element c 𝓜) * root_element c 𝓜 ^ (a : ℕ) =
        (𝓜.el x * Polynomial.X ^ (a : ℕ)).eval₂ (mv_to_adjoin c 𝓜) (root_element c 𝓜) := by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
    rw [dl_gen_mul, h1, hqr, Polynomial.eval₂_add, Polynomial.eval₂_mul, root_is_root, zero_mul, zero_add,
      Polynomial.eval₂_eq_sum_range' (mv_to_adjoin c 𝓜) (Nat.lt_succ_of_le hr), Finset.sum_range]

def bounded_table_construction : jacobian_data_structure Λ (total_variable_type c 𝓜) s (degree_bound_formula_degree_bound_table_construction g) 𝓜.W.natDegree Φ B :=
  { localization_adjoin_root.bounded_table_construction c 𝓜 h_impl_prop hc with
    deg := fun β => by
      have h1 := total_degree_nonincreasing c (𝓜.P β)
      have h2 := hg.2.2.2.2 β
      have h3 := h2.1
      show (eval2_hom_sum_elim c (𝓜.P β)).totalDegree < degree_bound_formula_degree_bound_table_construction g
      unfold degree_bound_formula_degree_bound_table_construction
      omega
    is_unit_and_deg := by
      refine ⟨(localization_adjoin_root.bounded_table_construction c 𝓜 h_impl_prop hc).is_unit_and_deg.1, ?_⟩
      have h1 := total_degree_nonincreasing c 𝓜.dl
      have h2 := hg.2.1.1
      show (eval2_hom_sum_elim c 𝓜.dl).totalDegree ≤ degree_bound_formula_degree_bound_table_construction g
      unfold degree_bound_formula_degree_bound_table_construction
      omega
    table := sign_type_from_embedding c 𝓜 hg h_impl_prop hc }

theorem main_conclusion_localization_adjoin_root : specialization_property_height_bound_assembly 𝓜 c (bounded_table_construction c 𝓜 hg h_impl_prop hc) :=
  localization_adjoin_root.main_conclusion_localization_adjoin_root c 𝓜 h_impl_prop hc

end Frame

theorem growth_bound_inequality_degree_bound_table_construction {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : degree_bound_formula_degree_bound_table_construction g + g ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  unfold degree_bound_formula_degree_bound_table_construction
  rcases Nat.eq_zero_or_pos g with h | h
  · subst h; norm_num
  · have h3 : (g + 2) ^ 3 = (g + 2) * (g + 2) * (g + 2) := by ring
    calc g + g * (2 * g) + 1 + g ≤ (g + 2) ^ 3 := by rw [h3]; nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem lift_is_pointwise_bounded {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G b ≤ G' b := by
  refine le_trans ?_ (hG.2 b)
  have fiber_product_construction : id ≤ G := fun x =>
    ((by omega : x ≤ x + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.1.2 x)
  rw [show 99 = 98 + 1 from rfl, Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le fiber_product_construction 98 (G b)

end degree_bound_table_construction

open degree_bound_table_construction in
theorem main_result_teichmuller_lift_construction_3 : degree_bound_table_construction := by
  intro G G' hG γ Φ B _ _ _ s 𝓜 g hg
  refine ⟨degree_bound_formula_degree_bound_table_construction g, 𝓜.W.natDegree, ?_, fun I h_impl_prop Λ _ c hc => ?_⟩
  · have h1 := growth_bound_inequality_degree_bound_table_construction hG.1 g
    have h2 := lift_is_pointwise_bounded hG g
    have h3 := hg.2.2.1.1
    omega
  · exact ⟨localization_adjoin_root.total_variable_type c 𝓜, inferInstance, inferInstance, bounded_table_construction c 𝓜 hg h_impl_prop hc, main_conclusion_localization_adjoin_root c 𝓜 hg h_impl_prop hc⟩

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
