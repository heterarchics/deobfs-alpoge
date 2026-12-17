module
public import Proofs.derivation_height_nonvanishing
public import Proofs.galois_valuation_integrality

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.master_implication_to
open MvPolynomial

variable (S : number_field_setup)

theorem integral_element_of_valuation_subring (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E)
    (a : S.G.pointed_stalk_hom S.E) :
    S.Integral O a := by
  classical
  have hx := gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation a
  obtain ⟨o, -, ho⟩ := hx.representative_satisfies_nonvanishing_condition
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_max_image Finset.univ (fun l => O.valuation (a.1.rep l)) ⟨o, Finset.mem_univ _⟩
  have hm0 : a.1.rep m ≠ 0 := by
    intro h
    have := hm o (Finset.mem_univ _)
    rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact ho this
  refine (galois_valuation_integrality_preservation.integral_criterion_valuation_2 S O a).2 ⟨_, hx, m, hΛ m, hm0, fun l => ?_⟩
  refine (O.valuation_le_one_iff _).1 ?_
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hm0)]
  exact hm l (Finset.mem_univ _)

theorem tau_orbit_difference_in_subgroup (h_smul_collinear : close_integral_pairs) (h_reg_cond : local_ring_condition) (mid_bound : iterate_fixed_point_torsion)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {O : ValuationSubring S.E} (cone_satisfaction : S.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds O) {p : ℕ} (hp : p.Prime)
    (w_pow_in_ring : O.valuation (p : S.E) < 1) {H : AddSubgroup (S.G.pointed_stalk_hom S.E)} (gauss_valuation_on_polynomials : divisible_subgroup H)
    {A : Set (S.G.pointed_stalk_hom S.E)} {τ : S.E ≃ₐ[S.k] S.E} (h_k_bound_6 : is_frobenius_approx O 1 τ)
    (h_tau_map : ∀ b, b ∈ H ↔ S.base_tag_true τ b ∈ H) (hτ2 : ∀ u : S.G.pointed_stalk_hom S.E, p ^ 2 • u = 0 → S.base_tag_true τ u = u)
    (h_tau_pos : ∀ x ∈ A, S.base_tag_true τ x ∈ A) (bound_helper : ∀ x ∈ A, IsOfFinAddOrder (S.base_tag_true τ x - x))
    (hsep : ∀ x ∈ A, ∀ x' ∈ A, ∀ u : S.G.pointed_stalk_hom S.E, p • u = 0 → x' - x - u ∈ H → u ∈ H) :
    ∀ x ∈ A, S.base_tag_true τ x - x ∈ H := by
  classical
  obtain ⟨H', H₁, hH, hH₁, h_h_exists⟩ := h_smul_collinear S O cone_satisfaction
  obtain ⟨-, hL⟩ := h_reg_cond S O cone_satisfaction
  have h_base_tag_mem : ∀ b ∈ H, S.base_tag_true τ b ∈ H := fun b hb => (h_tau_map b).1 hb
  have h2 : ∀ y, p ^ 2 • y ∈ H → S.base_tag_true τ y - y ∈ H := by
    intro y hy
    obtain ⟨h, hh, hph⟩ := gauss_valuation_on_polynomials (p ^ 2) (pow_ne_zero 2 hp.ne_zero) _ hy
    have hfix := hτ2 (y - h) (by rw [smul_sub, hph, sub_self])
    have e : S.base_tag_true τ y - y = S.base_tag_true τ h - h := by
      rw [map_sub] at hfix
      rw [← sub_eq_zero] at hfix ⊢
      rw [← hfix]; abel
    rw [e]
    exact sub_mem (h_base_tag_mem h hh) hh
  have a_pow_n_minus_one_bound : ∀ j : ℕ, ∀ x ∈ A, (S.base_tag_true τ ^ j) x ∈ A := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih => intro x hx; rw [pow_succ, Module.End.mul_apply]; exact ih _ (h_tau_pos x hx)
  intro x hx
  have hxi := integral_element_of_valuation_subring S hΛ O x
  have hd : S.base_tag_true τ x - x ∈ H₁ :=
    (h_h_exists _ ((hH _).2 (galois_valuation_integrality_preservation.integrality_preserved_by_galois_equiv S h_k_bound_6 hxi)) x ((hH _).2 hxi)).2
      (galois_valuation_integrality_preservation.galois_equiv_integral_conjugate S h_k_bound_6 hxi)
  obtain ⟨n, hnpos, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (bound_helper x hx)
  obtain ⟨e, he⟩ := galois_valuation_integrality_preservation.torsion_element_has_p_power_annihilator S hp w_pow_in_ring hL hH₁ hd hnpos.ne' hn
  by_contra hns
  obtain ⟨j, hj1, hj2⟩ :=
    galois_valuation_integrality_preservation.iterate_to_p_torsion_mod_subgroup mid_bound H (S.base_tag_true τ) h_base_tag_mem hp h2
      (by rw [he]; exact zero_mem _) hns
  obtain ⟨h, hh, hph⟩ := gauss_valuation_on_polynomials p hp.ne_zero _ hj2
  have hu : (S.base_tag_true τ ^ j) x - x - h ∈ H :=
    hsep x hx _ (a_pow_n_minus_one_bound j x hx) _ (by rw [smul_sub, hph, sub_self]) (by simpa using hh)
  exact hj1 (by simpa using add_mem hu hh)

end valuation_height_bounds_3.derivation_height_main.master_implication_to
