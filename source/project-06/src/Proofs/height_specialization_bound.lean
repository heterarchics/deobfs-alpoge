import Proofs.roth_theorem_height_bound
import Proofs.iterate_growth_bounds_4
import Proofs.height_extension_invariance

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial NumberField Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3 (g_lower_bound_linear iterate_growth_lower_bound_field_lifting_and_implicit_function poly_inequality_two_n_plus_one triple_iterate_bound_by_grassmann eval_vanishes_monotone
  system_condition_monotone_degree height_nonneg_height_reduction_main_theorem)
open Fintype (card)

namespace height_specialization_bounds

theorem height_preserved_under_rat_embedding (F : Type) [Field F] [NumberField F] (q : ℚ) : ht (algebraMap ℚ F q) = ht q := by
  rw [valuation_height_bounds_3.height_invariant_under_extension]

theorem specialization_field_extension {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (e : Fin s ↪ σ)
    (K : Type) [Field K] [Algebra ℚ K] (h : 𝒮.is_basis_x ρ c e) : 𝒮.is_basis_x ρ (algebraMap ℚ K ∘ c) e := by
  intro S' _ _ t ϑ hreg
  letI : Algebra ℚ S' := ((algebraMap K S').comp (algebraMap ℚ K)).toAlgebra
  exact h S' t ϑ hreg


theorem tower_growth_bounds_height_specialization_bounds {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (g m r s : ℕ) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    g * option_elimination_reduction.aux_bound_exp (G (G (G g))) (G (G (G g))) ^ G (G (G g)) ≤ 2 ^ G' g ∧
      G (G (G g)) ≤ 2 ^ G' g ∧ (G g + 1) ^ ((m + r) ^ s + 1) ≤ 2 ^ G' g ∧
      option_elimination_reduction.aux_bound_exp (G (G (G g))) (G (G (G g))) ^ 3 ≤ 2 ^ G' g := by
  have hK := poly_inequality_two_n_plus_one h g m r s hs ha
  have h_thousand_le : G g ≤ G (G g) := iterate_growth_lower_bound_field_lifting_and_implicit_function h.1 1 (G g)
  have h_g_dominates : g ≤ G g := iterate_growth_lower_bound_field_lifting_and_implicit_function h.1 1 g
  have wronskian_valuation_bounds_2 : 1 ≤ G g := by have := g_lower_bound_linear h.1 g; omega
  set M := G (G (G g))
  set C_times_plus_T_pow := option_elimination_reduction.aux_bound_exp M M
  set N := C_times_plus_T_pow ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1)
  set K := (N + 2) ^ 6 * C_times_plus_T_pow ^ 3 * (1 + G g ^ 2)
  have he1 : 1 ≤ C_times_plus_T_pow := Nat.one_le_pow _ _ (by omega)
  have n_le_iterate : N ≤ (N + 2) ^ 6 := le_trans (Nat.le_add_right N 2) (Nat.le_self_pow (by norm_num) _)
  have hp1 : 1 ≤ C_times_plus_T_pow ^ 3 * (1 + G g ^ 2) := Nat.mul_pos (Nat.pow_pos he1) (by omega)
  have noetherian_factorization : N ≤ K := by
    have : (N + 2) ^ 6 ≤ (N + 2) ^ 6 * (C_times_plus_T_pow ^ 3 * (1 + G g ^ 2)) := Nat.le_mul_of_pos_right _ hp1
    have e : K = (N + 2) ^ 6 * (C_times_plus_T_pow ^ 3 * (1 + G g ^ 2)) := by simp only [K]; ring
    omega
  have h_all_e_in_k2 : C_times_plus_T_pow ^ 3 ≤ K := by
    have reduction_coordinate_height_dichotomy : 1 ≤ (N + 2) ^ 6 := Nat.one_le_pow _ _ (by omega)
    calc C_times_plus_T_pow ^ 3 ≤ (N + 2) ^ 6 * C_times_plus_T_pow ^ 3 := Nat.le_mul_of_pos_left _ reduction_coordinate_height_dichotomy
      _ ≤ (N + 2) ^ 6 * C_times_plus_T_pow ^ 3 * (1 + G g ^ 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hKG : G g * K ≤ 2 ^ G' g := le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left K 1)) hK
  have hK2 : K ≤ 2 ^ G' g := le_trans (Nat.le_mul_of_pos_left K wronskian_valuation_bounds_2) hKG
  have hMN : M ≤ N := by simp only [N]; omega
  have house_pow_le_pow_house : (G g + 1) ^ ((m + r) ^ s + 1) ≤ N := by
    have := Nat.pow_le_pow_left (show G g + 1 ≤ G (G g) + 1 by omega) ((m + r) ^ s + 1)
    simp only [N]; omega
  refine ⟨?_, by omega, by omega, by omega⟩
  calc g * C_times_plus_T_pow ^ M ≤ G g * K := Nat.mul_le_mul h_g_dominates (by simp only [N] at noetherian_factorization; omega)
    _ ≤ 2 ^ G' g := hKG

end height_specialization_bounds

open height_specialization_bounds

theorem group_height_bound_implication_holds : height_specialization_bounds := by
  intro _ hT hS a G G' reduce_polynomial_identity_to_S h_dim_bound_2 h_tau_2 h_moment_condition F γ σ _ _ _ _ _ s r g e 𝒮 ρ c x ϑ hF ha h_intro_68 complex_sign_to_zmod2 hreg co_intertwining
  have hG : ∀ b, b + 2 ≤ G b := g_lower_bound_linear reduce_polynomial_identity_to_S.1
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have hs : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  set m := G (G (G g)) with hm
  have h1 : g ≤ G g := (Nat.le_add_right _ 2).trans (hG _)
  have h2 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (hG _)
  have h3 : G (G g) ≤ m := (Nat.le_add_right _ 2).trans (hG _)
  have h_size_param_class : 𝒮.size_bound_class ρ (G g) := system_condition_monotone_degree 𝒮 ρ h1 h_intro_68
  obtain ⟨κ, _, V', h_v_prime, hV'⟩ := h_moment_condition γ σ s r g 𝒮 ρ e ha' h_intro_68
  obtain ⟨ι, κ₂, _, _, Y, hι, h_kappa_prop, hY⟩ := h_tau_2 γ σ s r (G g) (G g) 𝒮 ρ hs ha le_rfl h_size_param_class
  let Y' : κ₂ → MvPolynomial ((γ ⊕ Bool) ⊕ ι) ℤ := fun i => rename (Sum.map Sum.inl id) (Y i)
  have h_card_sum : card (γ ⊕ Bool) ≤ m := by
    have := h_intro_68.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG g
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ₂ κ m m V' Y' h_card_sum (hι.trans h3)
    (fun i => polynomial_l1_norm_height.integrality_degree_monotone_polynomial_homogenization_lift (h2.trans h3) (h_v_prime i))
    (fun i => polynomial_l1_norm_height.degree_bound_rename_injective (polynomial_l1_norm_height.integrality_degree_monotone_polynomial_homogenization_lift h3 (h_kappa_prop i)) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, h_level_bounds, h_validity⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, h_total_degree_bound_4, hw⟩ := h_dim_bound_2 γ σ Ω s r g 𝒮 ρ e (c' ∘ Sum.inl) (t' ∘ e) (c' (.inr true))
        ha' h_intro_68 hvalid h_level_bounds (by rw [h_validity]; exact hind)
      obtain ⟨y, hy⟩ := (hY Ω (c' ∘ Sum.inl)).1 z q t₀ h_total_degree_bound_4 hw
      refine ⟨y, fun i => ?_⟩
      simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id]
      exact hy i)
  set c' : γ → F := algebraMap ℚ F ∘ c with h_def_c
  obtain ⟨y₀, hy₀⟩ := (hV' F x c' ϑ).2 ⟨specialization_field_extension 𝒮 ρ c e F complex_sign_to_zmod2, hreg, co_intertwining⟩
  set Ω := AlgebraicClosure F
  rcases hT' Ω (algebraMap F Ω ∘ x) (algebraMap F Ω ∘ Sum.elim c' fun b => cond b ϑ y₀) (by
      intro i
      rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]) with h_extra_26 | ⟨h_comp_x, h_y_in_omega⟩
  · left
    refine eval_vanishes_monotone (triple_iterate_bound_by_grassmann reduce_polynomial_identity_to_S g) ?_
    obtain ⟨H, hH, hb, hz⟩ := h_extra_26
    refine ⟨H, hH, hb, (algebraMap F Ω).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hz
  have h_solution_exists : option_elimination_reduction.fiber_nonempty_noether_lemma_and_nullstellensatz Y (algebraMap F (AlgebraicClosure F) ∘ c') := by
    refine ⟨h_comp_x, fun i => ?_⟩
    have := h_y_in_omega i
    simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id] at this
    exact this
  obtain ⟨E, _, _, _, im_norm_product_bound, total_coeff_degree, aux_bound, h_y_witness⟩ := hS γ ι κ₂ F m m Y c' (hι.trans h3)
    (fun i => polynomial_l1_norm_height.integrality_degree_monotone_polynomial_homogenization_lift h3 (h_kappa_prop i)) h_solution_exists
  have h_ce_upper : algebraMap F E ∘ c' = algebraMap ℚ E ∘ c := by
    funext k
    simp [c']
  obtain ⟨z, q, t₀, h_total_degree_bound_4, hw, hzy, hq_mem⟩ := (hY E (algebraMap ℚ E ∘ c)).2 im_norm_product_bound (by rw [← h_ce_upper]; exact h_y_witness)
  obtain ⟨hb1, hb2, h_growth_bound_7, h_vanishing_lift⟩ := tower_growth_bounds_height_specialization_bounds reduce_polynomial_identity_to_S g (card σ) r s hs ha
  classical
  right
  refine ⟨E, inferInstance, inferInstance, G g, Finset.univ.image im_norm_product_bound, z, q, t₀, h_total_degree_bound_4, hw, ?_, ?_, h_growth_bound_7, ?_,
    fun b k => by simpa using hzy b k, fun b I l k α => by simpa using hq_mem b I l k α⟩
  · rw [← Module.finrank_mul_finrank ℚ F E]
    exact le_trans (Nat.mul_le_mul hF total_coeff_degree) hb1
  · exact (Finset.card_image_le).trans (by simpa using (hι.trans h3).trans hb2)
  · intro w hw'
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hw'
    have hsum : ∑ j, ht (c' j) = ∑ j, ht (c j) := by
      simp only [c', Function.comp_apply, height_preserved_under_rat_embedding]
    have h0 : 0 ≤ 1 + ∑ j, ht (c j) := by
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => height_nonneg_height_reduction_main_theorem (c j)
      linarith
    have h_aux_bound_cubed : ((option_elimination_reduction.aux_bound_exp m m : ℕ) : ℝ) ^ 3 ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast h_vanishing_lift
    calc ht (im_norm_product_bound l) ≤ (option_elimination_reduction.aux_bound_exp m m : ℝ) ^ 3 * (1 + ∑ j, ht (c' j)) := by exact_mod_cast aux_bound l
      _ ≤ ((2 ^ G' g : ℕ) : ℝ) * (1 + ∑ j, ht (c j)) := by rw [hsum]; exact mul_le_mul_of_nonneg_right h_aux_bound_cubed h0
      _ = 2 ^ G' g * (1 + ∑ k, ht (c k)) := by push_cast; rfl

end bounded_height_framework.V.height_bound_roth_theorem
