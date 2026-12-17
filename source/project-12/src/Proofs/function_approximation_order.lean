import Proofs.quartic_eighth_power_expansion

noncomputable section
namespace bounded_height_framework.valuation_derivation_core.descent_data_structure_valuation_derivation_core_2
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [approximation_class_valuation_derivation_core K t]
  (C : descent_data_structure_valuation_derivation_core_2 K t) {k : ℕ} {f f' f'' g : unit_ball_subring_valuation_derivation_core K t}
include C
theorem single_function_approximation (hf : mem_gauss_valuation_set k f) (h : ∀ (R : data_struct K t) v, R.ρ v f ≠ 0) (hg : mem_gauss_valuation_set k g) : ∃ c, element_in_image_of_embedding c ∧ cross_pair_norm c ≤ cross_pair_norm g ∧
    ∀ π s d, element_in_image_of_embedding π → π ≠ 0 → g - c * f = π * s → element_in_image_of_embedding d → cross_pair_norm (s - d * f) < 1 → cross_pair_norm s < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  obtain ⟨c, hc, ho⟩ := opt C.h2 C.spec R (fun _ : Fin 1 => f) (fun _ => hf) R.root (fun a _ e i => by
    rw [Fin.sum_univ_one] at e
    rw [Subsingleton.elim i 0]; exact (mul_eq_zero.1 e).resolve_right (h R _)) hg
  exact ⟨c 0, (hc 0).1, (hc 0).2, fun π s d a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A => ho π s (fun _ => d) a1 a2
    (by rwa [Fin.sum_univ_one]) (fun _ => a_le_t_minus_invR_times_J_with_Q) (by rwa [Fin.sum_univ_one])⟩
theorem two_function_approximation (hf : mem_gauss_valuation_set k f) (hf' : mem_gauss_valuation_set k f') (h : ∀ (R : data_struct K t) v, ∀ a ∈ (R.G v).C, ∀ b ∈ (R.G v).C,
    a * R.ρ v f + b * R.ρ v f' = 0 → a = 0 ∧ b = 0) (hg : mem_gauss_valuation_set k g) : ∃ c c', element_in_image_of_embedding c ∧ element_in_image_of_embedding c' ∧ cross_pair_norm c ≤ cross_pair_norm g ∧ cross_pair_norm c' ≤ cross_pair_norm g ∧
    ∀ π s d d', element_in_image_of_embedding π → π ≠ 0 → g - (c * f + c' * f') = π * s → element_in_image_of_embedding d → element_in_image_of_embedding d' → cross_pair_norm (s - (d * f + d' * f')) < 1 →
      cross_pair_norm s < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  obtain ⟨c, hc, ho⟩ := opt C.h2 C.spec R ![f, f'] (Fin.forall_fin_two.2 ⟨hf, hf'⟩) R.root (fun a m e => by
    rw [Fin.sum_univ_two] at e
    exact Fin.forall_fin_two.2 (h R _ _ (m 0) _ (m 1) e)) hg
  exact ⟨c 0, c 1, (hc 0).1, (hc 1).1, (hc 0).2, (hc 1).2, fun π s d d' a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six => ho π s ![d, d'] a1 a2
    (by rw [Fin.sum_univ_two]; exact a3) (Fin.forall_fin_two.2 ⟨a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩) (by rw [Fin.sum_univ_two]; exact iterate_ack_four_le_ack_six)⟩
theorem three_function_approximation (hf : mem_gauss_valuation_set k f) (hf' : mem_gauss_valuation_set k f') (hf'' : mem_gauss_valuation_set k f'') (h : ∀ (R : data_struct K t) v, ∀ a ∈ (R.G v).C,
    ∀ b ∈ (R.G v).C, ∀ c ∈ (R.G v).C, a * R.ρ v f + b * R.ρ v f' + c * R.ρ v f'' = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (hg : mem_gauss_valuation_set k g) : ∃ c c' c'', element_in_image_of_embedding c ∧ element_in_image_of_embedding c' ∧ element_in_image_of_embedding c'' ∧ cross_pair_norm c ≤ cross_pair_norm g ∧ cross_pair_norm c' ≤ cross_pair_norm g ∧ cross_pair_norm c'' ≤ cross_pair_norm g ∧
    ∀ π s d d' d'', element_in_image_of_embedding π → π ≠ 0 → g - (c * f + c' * f' + c'' * f'') = π * s → element_in_image_of_embedding d → element_in_image_of_embedding d' → element_in_image_of_embedding d'' →
      cross_pair_norm (s - (d * f + d' * f' + d'' * f'')) < 1 → cross_pair_norm s < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  have three : ∀ {P : Fin 3 → Prop}, P 0 ∧ P 1 ∧ P 2 → ∀ i, P i := fun ⟨a, b, c⟩ i => by
    fin_cases i
    exacts [a, b, c]
  obtain ⟨c, hc, ho⟩ := opt C.h2 C.spec R ![f, f', f''] (three ⟨hf, hf', hf''⟩) R.root (fun a m e => by
    rw [Fin.sum_univ_three] at e
    exact three (h R _ _ (m 0) _ (m 1) _ (m 2) e)) hg
  exact ⟨c 0, c 1, c 2, (hc 0).1, (hc 1).1, (hc 2).1, (hc 0).2, (hc 1).2, (hc 2).2,
    fun π s d d' d'' a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 => ho π s ![d, d', d''] a1 a2 (by rw [Fin.sum_univ_three]; exact a3)
      (three ⟨a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩) (by rw [Fin.sum_univ_three]; exact a7)⟩
end bounded_height_framework.valuation_derivation_core.descent_data_structure_valuation_derivation_core_2
