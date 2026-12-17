module
public import Proofs.multivar_poly_vanishing

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g P)
    (hg : g ≤ g') : bounded_height_number_field_structure g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem poly_height_le_mono {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : bounded_univariate_poly_of_mv g q) (hg : g ≤ g') : bounded_univariate_poly_of_mv g' q :=
  ⟨h.1.trans hg, fun k => poly_degree_monotone_algebraic_independence_bounding (h.2 k) hg⟩

private theorem evaluation_degree_monotone_ball_containment_transcendence {τ R : Type} [CommRing R] {g g' : ℕ} {w : τ → R} {x : R}
    (h : has_degree_bound_vanishing g w x) (hg : g ≤ g') : has_degree_bound_vanishing g' w x := by
  obtain ⟨ν, hν, kernel_nonzero, hx⟩ := h
  exact ⟨ν, poly_height_le_mono hν hg, kernel_nonzero, hx⟩

private theorem monotone_in_L {ι : Type} [Fintype ι] [DecidableEq ι] {𝒟 : decomposition_data_ball_containment_transcendence ι} {g g' : ℕ}
    (h : 𝒟.field_extension_data g) (hg : g ≤ g') : 𝒟.field_extension_data g' :=
  ⟨h.card_le.trans hg, fun l => poly_height_le_mono (h.bounded l) hg, h.pos,
    poly_degree_monotone_algebraic_independence_bounding h.field_ext_data_3 hg, h.wronskian_dvd_e, h.lead_dvd_e⟩

private theorem g_dominates_identity_bounded_complexity_framework {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {k l : ℕ} (exists_compatible_beta : k ≤ l) (b : ℕ) :
    G^[k] b ≤ G^[l] b :=
  monotone_nat_of_le_succ (f := fun j => G^[j] b)
    (fun j => by simpa only [Function.iterate_succ_apply'] using g_dominates_identity_bounded_complexity_framework hG _) exists_compatible_beta

private theorem diophantine_approx_main_existence (hE : elimination_step_ball_containment_transcendence) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : transcendence_height_bounds G)
    (hC : main_decomposition_theorem_ball_containment_transcendence G) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] {g : ℕ}
    {S : Set (MvPolynomial ι ℤ)} {D : MvPolynomial ι ℤ} {t : ι → F} (hι : card ι ≤ g)
    (hS : set_has_degree_bound g S) (hD : bounded_height_number_field_structure g D) (ht : common_zeros_of_set S t) (h_diff_det : aeval t D ≠ 0)
    (n : ℕ) (T : Finset ι) (h : ℕ) (hn : T.card = n) (hgh : g ≤ h)
    (hroots : ∀ l ∉ T, has_degree_bound_vanishing h (fun i : T => t i) (t l)) :
    ∃ 𝒟 : decomposition_data_ball_containment_transcendence ι, 𝒟.field_extension_data (G^[2 * n + 1] h) ∧ 𝒟.dual_vector_structure t S D := by
  induction n using Nat.strong_induction_on generalizing T h with
  | _ n ih =>
  rcases hC ι F h S D t T (hι.trans hgh) (fun q hq => poly_degree_monotone_algebraic_independence_bounding (hS q hq) hgh)
    (poly_degree_monotone_algebraic_independence_bounding hD hgh) ht h_diff_det hroots with ⟨𝒟, hs, h_log_height_bound_3⟩ | hex
  · exact ⟨𝒟, monotone_in_L hs (iterate_monotone_teichmuller_lift_construction_3 hG (k := 1) (by omega) h), h_log_height_bound_3⟩
  obtain ⟨i, hi, hri⟩ := hE ι F (G h) T t hex
  have quadratic_form_real_part_nonnegativity : 0 < n := hn ▸ Finset.card_pos.2 ⟨i, hi⟩
  have h_extra_prop_2 := g_dominates_identity_bounded_complexity_framework hG (G h)
  obtain ⟨𝒟, hs, h_log_height_bound_3⟩ := ih (n - 1) (by omega) (T.erase i) (G (G h))
    (by rw [Finset.card_erase_of_mem hi, hn]) (hgh.trans ((g_dominates_identity_bounded_complexity_framework hG h).trans h_extra_prop_2))
    fun l hl => by
      by_cases hli : l = i
      · subst hli
        exact evaluation_degree_monotone_ball_containment_transcendence hri h_extra_prop_2
      · exact hT ι F (G h) T i t (t l) hi hri (evaluation_degree_monotone_ball_containment_transcendence
          (hroots l fun h_u_exists => hl (Finset.mem_erase.2 ⟨hli, h_u_exists⟩)) (g_dominates_identity_bounded_complexity_framework hG h))
  refine ⟨𝒟, ?_, h_log_height_bound_3⟩
  rwa [show G (G h) = G^[2] h from rfl, ← Function.iterate_add_apply,
    show 2 * (n - 1) + 1 + 2 = 2 * n + 1 by omega] at hs

theorem lift_preserves_base_transfer_ball_containment_transcendence_3 : prop_implication_i_schanuel_main := by
  intro hE G G' left_kernel_of_one_minus_eps hT hC ι F _ _ _ _ g S D t hι hS hD ht h_diff_det
  obtain ⟨𝒟, hs, h_log_height_bound_3⟩ := diophantine_approx_main_existence hE left_kernel_of_one_minus_eps.1 hT hC hι hS hD ht h_diff_det (card ι) Finset.univ g
    Finset.card_univ le_rfl fun l hl => absurd (Finset.mem_univ l) hl
  refine ⟨𝒟, monotone_in_L hs ?_, h_log_height_bound_3⟩
  have hsq : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_degree : 2 * card ι + 1 ≤ G^[99] g :=
    calc 2 * card ι + 1 ≤ G^[1] g := by
          have := left_kernel_of_one_minus_eps.1.2 g
          simp only [Function.iterate_one]
          nlinarith
      _ ≤ G^[99] g := iterate_monotone_teichmuller_lift_construction_3 left_kernel_of_one_minus_eps.1 (by omega) g
  exact (iterate_monotone_teichmuller_lift_construction_3 left_kernel_of_one_minus_eps.1 h_degree g).trans (left_kernel_of_one_minus_eps.2 g)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
