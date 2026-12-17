import Proofs.witt_vector_filtration_11
import Proofs.truncated_witt_construction

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration.witt_filtration_ideal_properties
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)
open Fintype (card)

private def filtr_submodule (K S : Type) [Field K] [CommRing S] [Algebra K S] (n : ℤ) (U : ℕ) :
    Submodule K S :=
  if 0 ≤ n + (U : ℤ) then ⊤ else ⊥

section section_name_32
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]

private theorem filtration_module_property (p m : ℕ) (μ : Type) :
    filtration_structure_witt_filtration_ideal_properties (filter_ideal_mv_poly (μ := μ) p m (filtr_submodule K S)) := by
  apply mv_poly_filtration_is_admissible
  · intro U a b hab
    unfold filtr_submodule
    by_cases h : 0 ≤ a + (U : ℤ)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · simp [filtr_submodule]
  · intro a b U U'
    unfold filtr_submodule
    by_cases h : 0 ≤ a + b + ((U + U' : ℕ) : ℤ)
    · rw [if_pos h]
      exact le_top
    · rw [if_neg h]
      by_cases ha : 0 ≤ a + (U : ℤ)
      · have hb : ¬ 0 ≤ b + (U' : ℤ) := by push_cast at h; omega
        rw [if_neg hb, Submodule.mul_bot]
      · rw [if_neg ha, Submodule.bot_mul]

private theorem monomial_in_filtration_witt_filtration_ideal_properties_2 {p m : ℕ} {μ : Type} {n : ℤ} (hn : 0 ≤ n)
    (f : computable_with_exp_bound S fun _ : μ => m + 1) : f ∈ filter_ideal_mv_poly p m (filtr_submodule K S) n := by
  refine fun d => ?_
  unfold filtr_submodule
  rw [if_pos (by positivity)]
  exact Submodule.mem_top

private theorem monomial_degree_bounded {p m : ℕ} {μ : Type} {n : ℤ} {f : computable_with_exp_bound S fun _ : μ => m + 1}
    (hf : f ∈ filter_ideal_mv_poly p m (filtr_submodule K S) n) {d : spanning_communicator_condition fun _ : μ => m + 1} (hd : f.coeff d ≠ 0) :
    0 ≤ n + (Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : μ => m + 1 => p ^ v.1.2) d : ℤ) := by
  have h := hf d
  unfold filtr_submodule at h
  split_ifs at h with h'
  · exact h'
  · exact absurd ((Submodule.mem_bot K).1 h) hd
private theorem monomial_X_in_filtration {p m : ℕ} {μ : Type} (w : tree_node_tree_pullback_submodule fun _ : μ => m + 1) {n : ℤ}
    (hn : 0 ≤ n + (p : ℤ) ^ w.1.2) :
    (X w : computable_with_exp_bound S fun _ : μ => m + 1) ∈ filter_ideal_mv_poly p m (filtr_submodule K S) n := by
  classical
  refine fun e => ?_
  by_cases he : Finsupp.single w 1 = e
  · subst he
    unfold filtr_submodule
    rw [if_pos]
    · exact Submodule.mem_top
    · simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using hn
  · rw [MvPolynomial.coeff_X, if_neg he]
    exact zero_mem _
end section_name_32

private theorem weight_index_decomposition {p m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (A : Finset κ) (I : spanning_communicator_condition fun _ : κ => m + 1) :
    Finsupp.weight (fun w : tree_node_tree_pullback_submodule fun _ : κ => m + 1 =>
        (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2) I =
      (index p m Γ I : ℤ) + ((∑ a ∈ Aᶜ, iterated_power_tower_bounded_height_finiteness p I a : ℕ) : ℤ) := by
  simp only [index, iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Aᶜ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq]
  by_cases ha : w.1.1 ∈ A
  · rw [if_pos ha, if_neg (by simpa using ha)]
    push_cast
    ring
  · rw [if_neg ha, if_pos (by simpa using ha)]
    push_cast
    ring

private theorem weight_index_sum_decomposition {p m : ℕ} {σ ν : Type} [Fintype ν] [DecidableEq σ]
    [DecidableEq ν] {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ) (I' : spanning_communicator_condition fun _ : σ ⊕ ν => m + 1) :
    Finsupp.weight (fun w : tree_node_tree_pullback_submodule fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 *
        ((Sum.elim (fun _ => (Γ : ℤ)) (fun _ => (Γ : ℤ) + 1) : σ ⊕ ν → ℤ) w.1.1 - 2 * w.1.2)) I' =
      (index p m Γ I' : ℤ) + ((∑ i, iterated_power_tower_bounded_height_finiteness p I' (Sum.inr i) : ℕ) : ℤ) := by
  simp only [index, iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  obtain ⟨⟨l, j⟩, hj⟩ := w
  cases l with
  | inl s => simp
  | inr i =>
    simp only [Sum.elim_inr, Sum.inr.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast
    ring

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

theorem count_with_offset [DecidableEq σ] [DecidableEq ν] (hSub : phase_map_structure_matrix_quadratic_forms_2) {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : valuation_ring_structure p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : spanning_communicator_condition fun _ : σ ⊕ ν => m + 1)
    (I : spanning_communicator_condition fun _ : κ => m + 1) (d : spanning_communicator_condition fun _ : ν × A => m + 1)
    (h : ((ev (computable_with_exp_bound S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (main_witt_vector_construction ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    index p m Γ I' + ∑ i, iterated_power_tower_bounded_height_finiteness p I' (Sum.inr i) ≤ index p m Γ I + ∑ a ∈ Aᶜ, iterated_power_tower_bounded_height_finiteness p I a +
      Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : ν × A => m + 1 => p ^ q.1.2) d := by
  let Φ : ℤ → Submodule K (computable_with_exp_bound S fun _ : ν × A => m + 1) := filter_ideal_mv_poly p m (filtr_submodule K S)
  have hΦ : filtration_structure_witt_filtration_ideal_properties Φ := filtration_module_property p m (ν × A)
  let ω : (tree_node_tree_pullback_submodule fun _ : κ => m + 1) → ℤ := fun w =>
    (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2
  let γ : σ ⊕ ν → ℤ := Sum.elim (fun _ => (Γ : ℤ)) fun _ => (Γ : ℤ) + 1
  have hC : ∀ s : WittVector p (computable_with_exp_bound S fun _ : ν × A => m + 1),
      graded_submodule_family p m Φ ω 0 (WittVector.map (C : _ →+* truncated_witt_vector_type m S ν κ A) s) := fun s =>
    graded_submodule_family.witt_vector_coeff_bound s fun j _ => monomial_in_filtration_witt_filtration_ideal_properties_2 (by
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      linarith) _
  have hS : ∀ s : WittVector p S, graded_submodule_family p m Φ ω 0 (WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap S (computable_with_exp_bound S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hK : ∀ s : WittVector p K, graded_submodule_family p m Φ ω 0 (WittVector.map (algebraMap K (truncated_witt_vector_type m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap K (truncated_witt_vector_type m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap K (computable_with_exp_bound S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have h_fast_growing : ∀ a ∈ A, graded_submodule_family p m Φ ω Γ (teichm_ller_lift p (fun _ : κ => m + 1) (computable_with_exp_bound S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine graded_submodule_family.teichm_ller_lift hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_pos ha, add_zero]
  have h_fast_growing_3 : ∀ a ∉ A, graded_submodule_family p m Φ ω (Γ + 1) (teichm_ller_lift p (fun _ : κ => m + 1) (computable_with_exp_bound S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine graded_submodule_family.teichm_ller_lift hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_neg ha]
    exact le_of_eq (by ring)
  have h_fast_growing_2 : ∀ a, graded_submodule_family p m Φ ω Γ (teichm_ller_lift p (fun _ : κ => m + 1) (computable_with_exp_bound S fun _ : ν × A => m + 1) a) := by
    intro a
    by_cases ha : a ∈ A
    · exact h_fast_growing a ha
    · exact graded_submodule_family.mono hΦ (by omega) (h_fast_growing_3 a ha)
  have h_main_11 : ∀ l, graded_submodule_family p m Φ ω Γ (matrix_column_witt_sum v A l) := by
    intro l
    refine graded_submodule_family.G_sum hSub hΦ _ _ fun a _ => ?_
    exact graded_submodule_family.mono hΦ (by omega) (graded_submodule_family.mul hSub hΦ (hS (v l a)) (h_fast_growing_2 a))
  have hx : ∀ l, graded_submodule_family p m Φ ω 0 (WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) (x l)) := fun l => hS _
  have h_w_exists_3 : ∀ q, graded_submodule_family p m Φ ω 1 (WittVector.map (C : _ →+* truncated_witt_vector_type m S ν κ A)
      (truncated_witt_vector_from_coeff (m := m) ρ x v A q)) := by
    intro q
    refine graded_submodule_family.witt_vector_coeff_bound _ fun j hj => ?_
    have hj' : j < m + 1 := by omega
    simp only [truncated_witt_vector_from_coeff, WittVector.coeff_mk, dif_pos hj']
    refine monomial_X_in_filtration _ ?_
    show (0 : ℤ) ≤ _ + (p : ℤ) ^ j
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    nlinarith
  have h_bound_61 : ∀ l, graded_submodule_family p m Φ ω (γ l) (main_witt_vector_construction ρ x v A l) := by
    rintro (s | i)
    · exact h_main_11 (.inl s)
    · have hT := (graded_submodule_family.eval_difference_jacobian hSub hΦ (WittVector.map (algebraMap K (truncated_witt_vector_type m S ν κ A)))
        (fun l => WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) (x l)) (matrix_column_witt_sum v A) hK hx
        (Int.natCast_nonneg Γ) h_main_11 (ρ i)).2
      show graded_submodule_family p m Φ ω ((Γ : ℤ) + 1) (_ + _ + _)
      refine (graded_submodule_family.add hSub hΦ (graded_submodule_family.add hSub hΦ (graded_submodule_family.mono hΦ (by omega) hT) ?_).1 ?_).1
      · refine graded_submodule_family.G_sum hSub hΦ _ _ fun a ha => ?_
        have h0 : graded_submodule_family p m Φ ω 0 (∑ l, eval₂ (WittVector.map (algebraMap K (truncated_witt_vector_type m S ν κ A)))
            (fun l => WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) (x l)) (pderiv l (ρ i)) *
              WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) (v l a)) :=
          graded_submodule_family.G_sum hSub hΦ _ _ fun l _ =>
            graded_submodule_family.mono hΦ (by omega) (graded_submodule_family.mul hSub hΦ (graded_submodule_family.eval hSub hΦ _ _ hK hx _) (hS _))
        exact graded_submodule_family.mono hΦ (by omega) (graded_submodule_family.mul hSub hΦ h0 (h_fast_growing_3 a (Finset.mem_compl.1 ha)))
      · refine graded_submodule_family.G_sum hSub hΦ _ _ fun a _ => ?_
        exact graded_submodule_family.mono hΦ (by omega) (graded_submodule_family.mul hSub hΦ (h_w_exists_3 (i, a)) (h_fast_growing a a.2))
  have hM := graded_submodule_family.monomial_2 hSub hΦ γ (main_witt_vector_construction ρ x v A) h_bound_61 I' I
  have h0 := monomial_degree_bounded hM h
  rw [weight_index_decomposition hΓ A I, weight_index_sum_decomposition hΓ I'] at h0
  omega

end bounded_height_framework_2.witt_vector_valuation_filtration.witt_filtration_ideal_properties
