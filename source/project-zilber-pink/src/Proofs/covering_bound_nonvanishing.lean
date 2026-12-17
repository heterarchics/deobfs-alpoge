import Proofs.subvariety_filtration
import Proofs.homogeneous_integrality_transfer

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.U.dependence_transfer_lemma
open matrix_quadratic_form_bounds MvPolynomial

theorem covering_bound_with_parameters (matrix_right_inverse : F.adjoin_range_T) (matrix_left_inverse : F.subharmonic_constancy) (proj_second_component : F.domain_regular_axiom) (product_height : m_property) {g M ω R : ℕ} {𝒯} {W : Set (triplet_structure g)} (lv : filtration_pair g M 𝒯)
    (hR : growth_param_conditions R) (hM : M ^ (2 * g) ≤ R) (hω : ω ≤ R) (hW : Sub M W) (hd : sparse_generator_exists Set.univ M (good_dim M W) ω W) :
    bounded_degree_cut Set.univ M (iterated_power_tower_bounded_height_finiteness 11 R) W := by
  classical
  have monomial_to_poly := product_height g M _ lv
  obtain ⟨τ₀, h₀⟩ := hW.2.1
  have sub : W ⊆ symm_implies g := by obtain ⟨T, -, e⟩ := hW.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (monomial_to_poly.ne τ₀ (sub h₀))
  obtain ⟨pr, hz, -⟩ := ((matrix_left_inverse _ _ _ _ _ monomial_to_poly).2 c₀).1 W hW ⟨τ₀, h₀, hc⟩
  have h_dim_eval : good_dim M W = _ := (proj_second_component _ _ _ _ _ monomial_to_poly).2 W c₀ hW ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, a2, -⟩ := matrix_right_inverse _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 h_dim_eval.le
  rw [← h_dim_eval] at a2
  have N : Fintype.card (separating_model_data g M) ≤ R := by simpa [two_mul] using hM
  have mem : ∀ P, (∀ τ ∈ W, rational_theta_series M τ c₀ ≠ 0 → aeval (F.proportional_entries_from (rational_theta_series M) c₀ τ) P = 0) → P ∈ F.affine_substitution (rational_theta_series M) c₀ W :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  generalize F.affine_substitution (rational_theta_series M) c₀ W = 𝔭 at pr hz hj mem
  generalize good_dim M W = w at j hj a2 hd
  have ev : ∀ P, aeval (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) P = 0 ↔ P ∈ 𝔭 := fun P => by
    rw [← comp_aeval_apply, aeval_X_left_apply]; exact Ideal.Quotient.eq_zero_iff_mem
  refine ⟨{P | complex_structure_matrix Set.univ (iterated_power_tower_bounded_height_finiteness 11 R) P ∧ P ∈ 𝔭}, fun P h => h.1, Set.Subset.antisymm (fun τ h => ?_) fun τ h => ?_⟩
  · refine ⟨sub h, ?_⟩
    rintro P ⟨⟨⟨n, -, p1⟩, -⟩, p2⟩
    exact (hz.ge h).2 P p2 n p1
  refine hz.le ⟨h.1, fun f f_i_nonzero d hf => by_contra fun successor_x => ?_⟩
  let e : Fin (w + 2) ≃ Option (Option (Fin w)) := (finSuccEquiv _).trans (finSuccEquiv w).optionCongr
  obtain ⟨n, n1, f', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := X.bounded_degree_homogeneous_annihilator (k := ℂ) (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) (fun o => o.elim c₀ j)
    (Ideal.Quotient.eq.2 (mem _ fun τ _ a => by simp [F.proportional_entries_from, a]))
    (fun P a => hj P ((ev _).1 (by rw [aeval_rename]; exact a))) (b := R) (lt_of_lt_of_le (by norm_num) hR)
    (fun a => by
      obtain ⟨n, P, p1, p2, ⟨⟨m, m1, double_poly_map⟩, -⟩, pow_four_le_two_pow⟩ := hd fun i => (e i).elim a fun o => o.elim c₀ j
      refine ⟨m, m1.trans ((Nat.cast_le.1 p1).trans hω), rename e P,
        (map_ne_zero_iff _ (rename_injective _ e.injective)).2 p2, double_poly_map.rename_isHomogeneous, ?_⟩
      have := (ev _).2 (mem (rename (fun i => (e i).elim a fun o => o.elim c₀ j) P) fun τ a1 _ => by
        have := X.aeval_homogeneous_scaling_rank_dimension_growth double_poly_map (rational_theta_series M τ c₀)⁻¹ (rational_theta_series M τ ∘ fun i => (e i).elim a fun o => o.elim c₀ j)
        rw [show aeval (rational_theta_series M τ ∘ _) P = 0 from pow_four_le_two_pow τ a1, mul_zero] at this
        rw [aeval_rename, ← this]; congr 2; ext i; exact div_eq_inv_mul _ _)
      rw [aeval_rename] at this ⊢
      exact this) (monomial_to_poly.ne τ h.1) hf ((ev f).2 f_i_nonzero) successor_x
  refine card_le_two_pow_T (h.2 f' ⟨⟨⟨n, n1.trans ((?_ : Le 11 R _) hR), bound_iterated⟩, fun _ => trivial⟩, (ev f').1 k_leq_R_bound⟩)
  have p_adic_prime_nonzero : ∀ i, Le i R R := fun _ => .le_of_le_R le_rfl
  have lam_eq : ∀ i, Le i R (Fintype.card (separating_model_data g M)) := fun _ => .le_of_le_R N
  have l1 : ∀ i, Le (i + 1) R (w + 1) := fun _ => .add (.le_of_le_R (a2.trans N)) .rational_num_bound
  have choice_q_H_pi_bound : ∀ i, Le (i + 2) R (w + 1 + 1) := fun i => .add (l1 i) .rational_num_bound
  exact ((choice_q_H_pi_bound 8).mul (((p_adic_prime_nonzero 7).pow (lam_eq 7)).mul ((Le.add (((choice_q_H_pi_bound 2).mul ((choice_q_H_pi_bound 1).mul .rational_num_bound)).mul ((lam_eq 4).mul (p_adic_prime_nonzero 4))) .rational_num_bound).pow
    (l1 6))))

theorem separating_extension (matrix_right_inverse : F.adjoin_range_T) (matrix_left_inverse : F.subharmonic_constancy) (proj_second_component : F.domain_regular_axiom) (product_height : m_property) : dependence_transfer_lemma := fun _ _ _ _ _ lv hR hM hω hW hd => by
  obtain ⟨𝒢, h1, h2⟩ := covering_bound_with_parameters matrix_right_inverse matrix_left_inverse proj_second_component product_height lv.1 hR hM hω hW hd
  refine ⟨𝒢, fun P h => ?_, h2⟩
  obtain ⟨⟨n, a, b⟩, c⟩ := h1 P h
  exact ⟨⟨n, le_one_of_le_enum hR (Le.mono (j := 11) fun _ => a), b⟩, c⟩

end approximation_growth_bounds.U.dependence_transfer_lemma
