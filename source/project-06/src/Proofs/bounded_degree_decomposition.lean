module
public import Proofs.bounded_degree_witness
public import Proofs.coeff_bound_arithmetic_2
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
open Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.coefficientwise_boundedness
open Fintype (card)

namespace decomposition_degree_guard

section approximation_condition_weighted_triple_approximation
variable {ν : Type}

theorem bounded_degree_product_decomposition_degree_guard {ι : Type} (s : Finset ι) {d b : ℕ} (f : ι → (MvPolynomial ν ℤ)[X])
    (hf : ∀ i ∈ s, field_extension_data d b (f i)) : field_extension_data (s.card * d) (s.card * (b + d + 1)) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : main_estimates_and_descent 0 (1 : MvPolynomial ν ℤ) := by
      simpa using polynomial_l1_norm_height.vgt_constant (σ := ν) (g := 0) (m := 1) (by simp)
    simpa using coeff_bound_const_poly h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h := poly_degree_coeff_bound_mul (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact config_degree_monotone h (by ring_nf; omega) (by ring_nf; omega)

theorem bounded_degree_power {d b : ℕ} {F : (MvPolynomial ν ℤ)[X]} (hF : field_extension_data d b F) (k : ℕ) :
    field_extension_data (k * d) (k * (b + d + 1)) (F ^ k) := by
  have h := bounded_degree_product_decomposition_degree_guard (Finset.range k) (fun _ => F) fun _ _ => hF
  simpa using h

theorem bounded_degree_linear_combination_decomposition_degree_guard {ι : Type} (s : Finset ι) (w : ι → ℤ) (M : ι → (MvPolynomial ν ℤ)[X]) {g d b : ℕ}
    (hw : ∑ i ∈ s, (w i).natAbs ≤ 2 ^ g) (hM : ∀ i ∈ s, field_extension_data d b (M i)) :
    field_extension_data d (g + b) (∑ i ∈ s, C (MvPolynomial.C (w i)) * M i) := by
  refine ⟨natDegree_sum_le_of_forall_le s _ fun i hi => (natDegree_C_mul_le _ _).trans (hM i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_C_mul]
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_), ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact ((hM i hi).2 k).1.trans (Nat.le_add_left _ _)
  · show polynomial_l1_norm_height.mv_polynomial_coefficient_sum_abs _ ≤ _
    refine (polynomial_l1_norm_height.mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
    calc ∑ i ∈ s, polynomial_l1_norm_height.mv_polynomial_coefficient_sum_abs (MvPolynomial.C (w i) * (M i).coeff k)
        ≤ ∑ i ∈ s, (w i).natAbs * 2 ^ b := Finset.sum_le_sum fun i hi => by
          refine (polynomial_l1_norm_height.mv_polynomial_l1_norm_mul_le _ _).trans (Nat.mul_le_mul ?_ ((hM i hi).2 k).2)
          rw [← MvPolynomial.monomial_zero', polynomial_l1_norm_height.mv_polynomial_l1_norm_monomial]
      _ = (∑ i ∈ s, (w i).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ b := Nat.mul_le_mul_right _ hw
      _ = 2 ^ (g + b) := by rw [pow_add]

theorem bounded_degree_rename_decomposition_degree_guard {ν' : Type} {d b : ℕ} {F : (MvPolynomial ν ℤ)[X]} (hF : field_extension_data d b F) (f : ν → ν') :
    field_extension_data d b (F.map (MvPolynomial.rename f).toRingHom) :=
  ⟨(natDegree_map_le).trans hF.1, fun k => by
    rw [coeff_map]; exact polynomial_l1_norm_height.degree_bound_rename_injective (hF.2 k) f⟩

end approximation_condition_weighted_triple_approximation

section structure_submodule_embedding_data
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))

def guard : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] := derivative 𝒮.W * ∏ l, (𝒮.A l * 𝒮.B)

omit [Fintype γ] [DecidableEq σ] in
theorem nondegeneracy_iff {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) :
    𝒮.place_good_condition c t ϑ ↔ poly_eval_via_split_hom c t ϑ 𝒮.W = 0 ∧ poly_eval_via_split_hom c t ϑ (guard 𝒮) ≠ 0 := by
  simp only [structure_submodule_embedding_data.place_good_condition, structure_submodule_embedding_data.single_entry_row, guard, poly_eval_via_split_hom, eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, div_ne_zero_iff]

omit [Fintype γ] [DecidableEq σ] in
theorem guard_nonvanishing_implies_B_nonvanishing {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (l : σ ⊕ Fin r)
    (h : poly_eval_via_split_hom c t ϑ (guard 𝒮) ≠ 0) : poly_eval_via_split_hom c t ϑ 𝒮.B ≠ 0 := by
  simp only [guard, poly_eval_via_split_hom, eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies] at h ⊢
  exact (h.2 l).2

def polynomial_of_mvar_eval (P : MvPolynomial (σ ⊕ Fin r) ℤ) (g : ℕ) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] :=
  ∑ α ∈ P.support, C (MvPolynomial.C (P.coeff α)) * ((∏ l, 𝒮.A l ^ α l) * 𝒮.B ^ (g - α.sum fun _ e => e))

omit [Fintype γ] [DecidableEq σ] in
theorem eval_auxiliary_polynomial_identity {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (P : MvPolynomial (σ ⊕ Fin r) ℤ)
    {g : ℕ} (hP : P.totalDegree ≤ g) (hB : poly_eval_via_split_hom c t ϑ 𝒮.B ≠ 0) :
    poly_eval_via_split_hom c t ϑ (polynomial_of_mvar_eval 𝒮 P g) = MvPolynomial.aeval (𝒮.single_entry_row c t ϑ) P * poly_eval_via_split_hom c t ϑ 𝒮.B ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
  simp only [polynomial_of_mvar_eval, poly_eval_via_split_hom, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_finsetProd, eval₂_pow]
  refine Finset.sum_congr rfl fun α hα => ?_
  have total_coeff_degree : (α.sum fun _ e => e) ≤ g := (MvPolynomial.le_totalDegree hα).trans hP
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at total_coeff_degree ⊢
  simp only [poly_eval_via_split_hom] at hB
  simp only [structure_submodule_embedding_data.single_entry_row, poly_eval_via_split_hom, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    pow_sub₀ _ hB total_coeff_degree]
  simp [ring_hom_from_pq]
  field_simp

def interpolation_linear_polynomial (e : Fin s ↪ σ) (j : Fin s) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] :=
  𝒮.A (.inl (e j)) - C (MvPolynomial.X (.inr j)) * 𝒮.B

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem interpolation_eval_identity {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (e : Fin s ↪ σ) (j : Fin s) :
    poly_eval_via_split_hom c t ϑ (interpolation_linear_polynomial 𝒮 e j) = poly_eval_via_split_hom c t ϑ (𝒮.A (.inl (e j))) - t j * poly_eval_via_split_hom c t ϑ 𝒮.B := by
  simp [interpolation_linear_polynomial, poly_eval_via_split_hom, ring_hom_from_pq]

def extend_variable_renaming (F : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) : (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)[X] :=
  F.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom

omit [Fintype γ] in
theorem eval_sum_elim_variable_swap {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (F : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) :
    poly_eval_via_split_hom (Sum.elim c Empty.elim) t ϑ (extend_variable_renaming F) = poly_eval_via_split_hom c t ϑ F := by
  unfold poly_eval_via_split_hom extend_variable_renaming
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [ring_hom_from_pq]
  · rcases i with i | i <;> simp [ring_hom_from_pq]

end structure_submodule_embedding_data

section Bounds
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))

omit [Fintype γ] [DecidableEq σ] in
theorem guard_complexity_bound {g : ℕ} (hW : field_extension_data g g 𝒮.W) (hB : field_extension_data g g 𝒮.B) (hA : ∀ l, field_extension_data g g (𝒮.A l)) :
    field_extension_data (g + (card σ + r) * (g + g)) (g + g + (card σ + r) * (g + g + (g + 1) + (g + g) + 1) + (g + 1))
      (guard 𝒮) := by
  have h := poly_degree_coeff_bound_mul (derivative_bound_preservation hW)
    (bounded_degree_product_decomposition_degree_guard Finset.univ (fun l => 𝒮.A l * 𝒮.B) fun l _ => poly_degree_coeff_bound_mul (hA l) hB)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  exact h

omit [Fintype γ] [DecidableEq σ] in
theorem poly_transform_complexity_bound {g : ℕ} (hB : field_extension_data g g 𝒮.B) (hA : ∀ l, field_extension_data g g (𝒮.A l)) {P : MvPolynomial (σ ⊕ Fin r) ℤ}
    (hP : main_estimates_and_descent g P) :
    field_extension_data ((card σ + r) * (g * g) + g * g)
      (g + ((card σ + r) * (g * (g + g + 1) + g * g + 1) + g * (g + g + 1) + ((card σ + r) * (g * g) + 1)))
      (polynomial_of_mvar_eval 𝒮 P g) := by
  refine bounded_degree_linear_combination_decomposition_degree_guard _ _ _ hP.2 fun α hα => ?_
  have hle : ∀ l, α l ≤ g := fun l => (polynomial_l1_norm_height.support_exponent_le_total_degree_polynomial_l1_norm_height P hα l).trans hP.1
  have H_product_rule := bounded_degree_product_decomposition_degree_guard Finset.univ (fun l => 𝒮.A l ^ α l) fun l _ =>
    config_degree_monotone (bounded_degree_power (hA l) (α l)) (Nat.mul_le_mul_right _ (hle l)) (Nat.mul_le_mul_right _ (hle l))
  have house_pow_le_pow_house := config_degree_monotone (bounded_degree_power hB (g - α.sum fun _ e => e)) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h := poly_degree_coeff_bound_mul H_product_rule house_pow_le_pow_house
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  exact h

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem embedding_index_complexity_bound {g : ℕ} (hB : field_extension_data g g 𝒮.B) (hA : ∀ l, field_extension_data g g (𝒮.A l)) (e : Fin s ↪ σ) (j : Fin s) :
    field_extension_data g (g + 3) (interpolation_linear_polynomial 𝒮 e j) := by
  have hX : field_extension_data 0 1 (C (MvPolynomial.X (.inr j)) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) :=
    coeff_bound_const_poly (polynomial_l1_norm_height.mvpoly_variable_satisfies _)
  have h := poly_degree_coeff_bound_mul hX hB
  exact poly_degree_coeff_bound_sub (config_degree_monotone (hA _) le_rfl (by omega)) (config_degree_monotone h (by omega) (by omega))

theorem growth_lower_bound_schanuel_height_main {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (g : ℕ) {y : ℕ} (hy : y ≤ 16 * (a + g + 2) ^ 3) :
    y ≤ G g := by
  have hx : 2 ≤ a + g + 2 := by omega
  have pow_k_eq_16 : 16 ≤ (a + g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (a + g + 2) ^ 4 := Nat.pow_le_pow_left hx 4
  have h7 : (a + g + 2) ^ 7 ≤ (a + g + 2) ^ ((a + 10) ^ 2) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  calc y ≤ 16 * (a + g + 2) ^ 3 := hy
    _ ≤ (a + g + 2) ^ 4 * (a + g + 2) ^ 3 := Nat.mul_le_mul_right _ pow_k_eq_16
    _ = (a + g + 2) ^ 7 := by ring
    _ ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g := h7
    _ ≤ G g := hG.2 g

end Bounds

end decomposition_degree_guard

open decomposition_degree_guard in
theorem hilbert_nullstellensatz_main_bounded_solvability_iteration : hilbert_nullstellensatz_property := by
  intro a G hG γ σ _ _ _ s r g 𝒮 ρ e ha hS
  obtain ⟨-, hW, hB, hA, hρ⟩ := hS
  have hW' : field_extension_data g g 𝒮.W := hW
  have hB' : field_extension_data g g 𝒮.B := hB
  have hA' : ∀ l, field_extension_data g g (𝒮.A l) := hA
  set x := a + g + 2 with h_x_def
  have hL : card σ + r ≤ x := by omega
  have hg : g ≤ x := by omega
  have h1 : 1 ≤ x := by omega
  have hx2 : x * x ≤ x * x * x := Nat.le_mul_of_pos_right _ h1
  have hx1 : x ≤ x * x * x := by nlinarith
  have hx0 : 1 ≤ x * x * x := by nlinarith
  have h_poly_ineq_2 : x ^ 3 = x * x * x := by ring
  refine ⟨Fin r ⊕ Fin s, inferInstance, fun _ => extend_variable_renaming (guard 𝒮),
    Sum.elim (fun i => extend_variable_renaming (polynomial_of_mvar_eval 𝒮 (ρ i) g)) (fun j => extend_variable_renaming (interpolation_linear_polynomial 𝒮 e j)), fun j => ⟨?_, ?_⟩, ?_⟩
  · refine config_degree_monotone (bounded_degree_rename_decomposition_degree_guard (guard_complexity_bound 𝒮 hW' hB' hA') _) (growth_lower_bound_schanuel_height_main hG g ?_) (growth_lower_bound_schanuel_height_main hG g ?_)
    · rw [← h_x_def, h_poly_ineq_2]
      calc g + (card σ + r) * (g + g) ≤ x + x * (x + x) := by gcongr
        _ ≤ 16 * (x * x * x) := by nlinarith
    · rw [← h_x_def, h_poly_ineq_2]
      calc g + g + (card σ + r) * (g + g + (g + 1) + (g + g) + 1) + (g + 1)
          ≤ x + x + x * (x + x + (x + 1) + (x + x) + 1) + (x + 1) := by gcongr
        _ ≤ 16 * (x * x * x) := by nlinarith
  · rcases j with i | j
    · refine config_degree_monotone (bounded_degree_rename_decomposition_degree_guard (poly_transform_complexity_bound 𝒮 hB' hA' (hρ i)) _) (growth_lower_bound_schanuel_height_main hG g ?_)
        (growth_lower_bound_schanuel_height_main hG g ?_)
      · rw [← h_x_def, h_poly_ineq_2]
        calc (card σ + r) * (g * g) + g * g ≤ x * (x * x) + x * x := by gcongr
          _ ≤ 16 * (x * x * x) := by nlinarith
      · rw [← h_x_def, h_poly_ineq_2]
        calc g + ((card σ + r) * (g * (g + g + 1) + g * g + 1) + g * (g + g + 1) + ((card σ + r) * (g * g) + 1))
            ≤ x + (x * (x * (x + x + 1) + x * x + 1) + x * (x + x + 1) + (x * (x * x) + 1)) := by gcongr
          _ ≤ 16 * (x * x * x) := by nlinarith
    · refine config_degree_monotone (bounded_degree_rename_decomposition_degree_guard (embedding_index_complexity_bound 𝒮 hB' hA' e j) _) (growth_lower_bound_schanuel_height_main hG g ?_)
        (growth_lower_bound_schanuel_height_main hG g ?_)
      · rw [← h_x_def, h_poly_ineq_2]; nlinarith
      · rw [← h_x_def, h_poly_ineq_2]; nlinarith
  · intro S _ c t ϑ
    constructor
    · intro h j h_w_nonneg hD
      rw [eval_sum_elim_variable_swap] at hD
      obtain ⟨h_delta_bound_4, ht⟩ := h ((nondegeneracy_iff 𝒮 c t ϑ).2 ⟨h_w_nonneg, hD⟩)
      rcases j with i | j
      · simp only [Sum.elim_inl]
        rw [eval_sum_elim_variable_swap, eval_auxiliary_polynomial_identity 𝒮 c t ϑ _ (hρ i).1 (guard_nonvanishing_implies_B_nonvanishing 𝒮 (.inr i) hD), h_delta_bound_4 i, zero_mul]
      · simp only [Sum.elim_inr]
        rw [eval_sum_elim_variable_swap, interpolation_eval_identity]
        have hB0 := guard_nonvanishing_implies_B_nonvanishing 𝒮 (.inl (e j)) hD
        have h2 := ht j
        simp only [structure_submodule_embedding_data.single_entry_row] at h2
        rw [div_eq_iff hB0] at h2
        rw [h2, sub_self]
    · intro h hreg
      obtain ⟨h_w_nonneg, hD⟩ := (nondegeneracy_iff 𝒮 c t ϑ).1 hreg
      have hD' : poly_eval_via_split_hom (Sum.elim c Empty.elim) t ϑ (extend_variable_renaming (guard 𝒮)) ≠ 0 := by rwa [eval_sum_elim_variable_swap]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have hB0 := guard_nonvanishing_implies_B_nonvanishing 𝒮 (.inr i) hD
        have h2 := h (.inl i) h_w_nonneg hD'
        simp only [Sum.elim_inl] at h2
        rw [eval_sum_elim_variable_swap, eval_auxiliary_polynomial_identity 𝒮 c t ϑ _ (hρ i).1 hB0] at h2
        exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hB0)
      · have hB0 := guard_nonvanishing_implies_B_nonvanishing 𝒮 (.inl (e j)) hD
        have h2 := h (.inr j) h_w_nonneg hD'
        simp only [Sum.elim_inr] at h2
        rw [eval_sum_elim_variable_swap, interpolation_eval_identity, sub_eq_zero] at h2
        simp only [structure_submodule_embedding_data.single_entry_row]
        rw [div_eq_iff hB0, h2]
end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
