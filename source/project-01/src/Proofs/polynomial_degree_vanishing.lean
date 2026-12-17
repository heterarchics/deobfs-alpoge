module
public import Proofs.bounded_degree_witness
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices
open Fintype (card)

namespace polynomial_degree_vanishing

theorem poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 {ν : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial ν ℤ)} (h : g ≤ g')
    (hq : bounded_univariate_poly_of_mv g q) : bounded_univariate_poly_of_mv g' q :=
  ⟨hq.1.trans h, fun k => polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding h (hq.2 k)⟩

theorem quartic_lower_bound {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) ((by norm_num : 4 ≤ 100).trans
      (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem valuation_mul_mono {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) {K : ℕ} (hK : K ≤ 2 * a * a + 1) (y : ℕ) : K * y ≤ G y := by
  refine le_trans ?_ (hG.2 y)
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  have hX : a + 2 ≤ a + y + 2 := by omega
  have hK' : K ≤ (a + y + 2) * (a + y + 2) * (a + y + 2) := by nlinarith
  calc K * y ≤ ((a + y + 2) * (a + y + 2) * (a + y + 2)) * (a + y + 2) := Nat.mul_le_mul hK' (by omega)
    _ = (a + y + 2) ^ 4 := by ring
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) ((by norm_num : 4 ≤ 100).trans
      (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem nat_polynomial_degree_bound {a m r s : ℕ} (hs : s ≤ m) (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    m * r + m * ((m + r) ^ s * (m + r)) + 1 ≤ 2 * a * a + 1 := by
  have h1 : m + r + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have h2 : (m + r) ^ s * (m + r) ≤ a :=
    calc (m + r) ^ s * (m + r) = (m + r) ^ (s + 1) := (pow_succ _ _).symm
      _ ≤ (m + r + 1) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (m + r + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ a := ha
  have h3 : m * r ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
  have h4 : m * ((m + r) ^ s * (m + r)) ≤ a * a := Nat.mul_le_mul (by omega) h2
  nlinarith

theorem multivariate_polynomial_height_transfer (bounded_integral_power_and_root : bounded_degree_witness) {γ ι : Type} {s b B : ℕ} (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (D P : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) (hW : W.Monic) (h_bound_108 : bounded_univariate_poly_of_mv b W)
    (hD : bounded_univariate_poly_of_mv b D) (hP : bounded_univariate_poly_of_mv b P) (hB : (b + 2) ^ 4 ≤ B)
    (Q : ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'], (γ → S) → (ι → S) → (Fin s → S') → S' → Prop)
    (hQ : ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S) (u : ι → S) (t : Fin s → S')
      (ϑ : S'), Q S S' c u t ϑ ↔ (poly_eval_via_split_hom (algebraMap S S' ∘ c) t ϑ W = 0 →
        poly_eval_via_split_hom (algebraMap S S' ∘ Sum.elim c u) t ϑ D ≠ 0 → poly_eval_via_split_hom (algebraMap S S' ∘ Sum.elim c u) t ϑ P = 0)) :
    bounded_parametric_solution (fun S _ _ c u => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), Q S S' c u t ϑ) B := by
  obtain ⟨κ, hκ, Y, hY, hiff⟩ := bounded_integral_power_and_root γ ι s b W D P hW h_bound_108 hD hP
  let f : γ ⊕ ι → γ ⊕ ι ⊕ Empty := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  refine ⟨Empty, κ, inferInstance, hκ, fun i => rename f (Y i), by simp,
    fun i => polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding hB (polynomial_l1_norm_height.height_rename_height_degree_bounds_2 (hY i) f), ?_⟩
  intro S _ _ c u
  have hcomp : ∀ w : Empty → S, Sum.elim c (Sum.elim u w) ∘ f = Sum.elim c u := by
    intro w
    funext x
    rcases x with x | x <;> rfl
  constructor
  · intro h
    refine ⟨Empty.elim, fun i => ?_⟩
    rw [aeval_rename, hcomp]
    exact (hiff S c u).1 (fun S' _ _ t ϑ => (hQ S S' c u t ϑ).1 (h S' t ϑ)) i
  · rintro ⟨w, hw⟩ S' _ _ t ϑ
    refine (hQ S S' c u t ϑ).2 ?_
    refine (hiff S c u).2 (fun i => ?_) S' t ϑ
    have := hw i
    rwa [aeval_rename, hcomp] at this

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (n : ℕ)

def partial_derivative_vanishing_condition (b : Fin (card σ)) (i : Fin r) (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
    (u : variable_index_type_bounded_solvability_iteration γ σ s r n → S) (t : Fin s → S') (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  𝒮.analytic_extension_into_cone c' t ϑ → ∑ l, aeval (𝒮.coeff_in_W_of_sum_mem c' t ϑ) (pderiv l (ρ i)) *
    (𝒮.coeff_in_W_of_sum_mem c' t ϑ l * 𝒮.partial_derivative_log_ratio c' t ϑ (Sum.elim (algebraMap S S' ∘ base_variable_extraction u b) 0) l) = 0

def minimal_at_v (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (S : Type) [Field S] (S' : Type) [Field S']
    [Algebra S S'] (c : γ → S) (u : variable_index_type_bounded_solvability_iteration γ σ s r n → S) (t : Fin s → S') (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  𝒮.analytic_extension_into_cone c' t ϑ → ∀ y, 𝒮.det_update_col_def c' t ϑ I ≠ 0 →
    let v := 𝒮.partial_derivative_log_ratio c' t ϑ (Sum.elim (algebraMap S S' ∘ base_variable_extraction u b) y)
    (∀ j, v (I j) = 0) → v l ^ n +
      ∑ k, aeval (fun I' => 𝒮.det_update_col_def c' t ϑ I' / 𝒮.det_update_col_def c' t ϑ I) (polynomial_family_construction u b I l k) * v l ^ (k : ℕ) = 0

def analytic_data_structure : (Fin (card σ) × Fin r) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r)) →
    ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (variable_index_type_bounded_solvability_iteration γ σ s r n → S) → Prop :=
  fun j S _ _ c u => match j with
    | .inl (b, i) => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), partial_derivative_vanishing_condition 𝒮 ρ n b i S S' c u t ϑ
    | .inr (b, I, l) => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        minimal_at_v 𝒮 n b I l S S' c u t ϑ

theorem vanishing_dependence_equiv_main_condition (S : Type) [Field S] [CharZero S] (c : γ → S) (u : variable_index_type_bounded_solvability_iteration γ σ s r n → S) :
    (∀ j, analytic_data_structure 𝒮 ρ n j S c u) ↔ universal_solution_property 𝒮 ρ c n (base_variable_extraction u) (polynomial_family_construction u) := by
  constructor
  · intro h S' _ _ t ϑ hreg b
    exact ⟨fun i => h (.inl (b, i)) S' t ϑ hreg, fun I y hm ratio_le_sum_cross l => h (.inr (b, I, l)) S' t ϑ hreg y hm ratio_le_sum_cross⟩
  · rintro h (⟨b, i⟩ | ⟨b, I, l⟩)
    · intro S' _ _ t ϑ hreg
      exact (h S' t ϑ hreg b).1 i
    · intro S' _ _ t ϑ hreg y hm _ ratio_le_sum_cross
      exact (h S' t ϑ hreg b).2 I y hm ratio_le_sum_cross l

end polynomial_degree_vanishing

open polynomial_degree_vanishing in
theorem triple_iteration_bounded_solvability : implies_triple_iteration := by
  intro h_closed_bound bounded_integral_power_and_root htan hint a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hsize
  obtain ⟨hmono, jacobian_eq_2, hconj⟩ := h_closed_bound
  have hW : bounded_univariate_poly_of_mv (G g) 𝒮.W :=
    poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 ((Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num : (4 : ℕ) ≠ 0) _).trans (quartic_lower_bound hG g)))
      hsize.2.1
  have hB : (G g + 2) ^ 4 ≤ G^[2] g := quartic_lower_bound hG (G g)
  have h_finite_set_2 : ∀ j, bounded_parametric_solution (analytic_data_structure 𝒮 ρ n j) (G^[2] g) := by
    rintro (⟨b, i⟩ | ⟨b, I, l⟩)
    · obtain ⟨D, P, hD, hP, hiff⟩ := htan a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize b i
      exact multivariate_polynomial_height_transfer bounded_integral_power_and_root 𝒮.W D P 𝒮.monic hW hD hP hB (partial_derivative_vanishing_condition 𝒮 ρ n b i)
        (fun S _ S' _ _ c u t ϑ => hiff S S' c u t ϑ)
    · obtain ⟨D, P, hD, hP, hiff⟩ := hint a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize b I l
      exact multivariate_polynomial_height_transfer bounded_integral_power_and_root 𝒮.W D P 𝒮.monic hW hD hP hB (minimal_at_v 𝒮 n b I l)
        (fun S _ S' _ _ c u t ϑ => hiff S S' c u t ϑ)
  have hK : card ((Fin (card σ) × Fin r) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r))) + 1 ≤
      2 * a * a + 1 := by
    simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using nat_polynomial_degree_bound hs ha
  exact jacobian_eq_2 _ _ _ _ _ (vanishing_dependence_equiv_main_condition 𝒮 ρ n) (hmono _ _ _ _ _ (valuation_mul_mono hG hK (G^[2] g)) (hconj _ _ _ _ _ h_finite_set_2))

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
