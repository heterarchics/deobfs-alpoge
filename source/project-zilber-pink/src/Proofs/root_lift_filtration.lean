import Mathlib
import Proofs.analytic_germ_valuation
import Proofs.germ_ring_structure
import Proofs.simple_root_lift

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.P
namespace germ_ring_hom_polynomial_evaluation

open Polynomial Filter Topology

noncomputable section

theorem unit_evaluation_nonzero {u : main_hypotheses_bundle_automorphic_transfer_framework_2} (hu : IsUnit u) : ev u ≠ 0 := (hu.map ev).ne_zero

theorem nat_cast_nonzero_in_vertical_submodule (n : ℕ) (hn : n ≠ 0) : (n : main_hypotheses_bundle_automorphic_transfer_framework_2) ≠ 0 := by
  intro h
  have h2 := congrArg ev h
  rw [map_natCast, map_zero] at h2
  exact hn (by exact_mod_cast h2)

theorem one_id_germ_ring_hom_polynomial_evaluation (f : main_hypotheses_bundle_automorphic_transfer_framework_2) : sc_implies 1 f = f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  apply Subtype.ext
  show (((g ∘ fun t : ℂ => t ^ ((1 : ℕ+) : ℕ)) : ℂ → ℂ) : germ_at_zero) = ((g : ℂ → ℂ) : germ_at_zero)
  congr 1
  funext t
  simp

theorem comp_mul_2 (h0 : poly_p) (e e' : ℕ+) : (sc_implies e').comp (sc_implies e) = sc_implies (e' * e) :=
  RingHom.ext fun f => h0.1 e' e f

theorem iterated_derivative_root_multiplicity (p : ℂ[X]) (t : ℂ) :
    ∀ k, k ≤ p.rootMultiplicity t →
      (derivative^[k] p).rootMultiplicity t = p.rootMultiplicity t - k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have bounded_integral_power_and_root : (derivative^[k] p).IsRoot t :=
      (rootMultiplicity_pos'.mp (by omega)).2
    rw [Function.iterate_succ_apply', derivative_rootMultiplicity_of_root bounded_integral_power_and_root, h1]
    omega

theorem root_lift_to_filtration (h0 : poly_p) (h1 : poly_q) (ν : ℕ) :
    ∀ (F : main_hypotheses_bundle_automorphic_transfer_framework_2[X]) (y0_in_domain_X : ℂ), F.map ev ≠ 0 → (F.map ev).rootMultiplicity y0_in_domain_X = ν → 0 < ν →
      ∃ (e : ℕ+) (y : main_hypotheses_bundle_automorphic_transfer_framework_2), ev y = y0_in_domain_X ∧ (F.map (sc_implies e)).IsRoot y := by
  classical
  have : IsDomain main_hypotheses_bundle_automorphic_transfer_framework_2 := h0.2.2.2
  refine Nat.strong_induction_on ν ?_
  intro ν ih F y0_in_domain_X hF hν hpos
  have hd : ((derivative^[ν-1] F).map ev).rootMultiplicity y0_in_domain_X = 1 := by
    rw [← iterate_derivative_map, iterated_derivative_root_multiplicity _ _ _ (by omega), hν]
    omega
  obtain ⟨one_le_y_x, hy1, hr1⟩ := h1 _ y0_in_domain_X hd
  obtain ⟨G, hG⟩ : ∃ G : main_hypotheses_bundle_automorphic_transfer_framework_2[X], G = taylor one_le_y_x F := ⟨_, rfl⟩
  have h_map_eq_taylor : G.map ev = taylor y0_in_domain_X (F.map ev) := by
    rw [hG, map_taylor, hy1]
  have h_min_spec : taylor y0_in_domain_X (F.map ev) ≠ 0 := by rwa [Ne, taylor_eq_zero]
  have pred_trace : (taylor y0_in_domain_X (F.map ev)).natTrailingDegree = ν := by
    rw [← hν, rootMultiplicity_eq_natTrailingDegree, taylor_apply]
  have h_coeff_vanishing : ∀ l, l < ν → ev (G.coeff l) = 0 := by
    intro l hl
    have h2 : (G.map ev).coeff l = 0 := by
      rw [h_map_eq_taylor]; exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    rwa [coeff_map] at h2
  have coeff_ne_zero_5 : ev (G.coeff ν) ≠ 0 := by
    have h2 : (G.map ev).coeff ν ≠ 0 := by
      rw [h_map_eq_taylor, ← pred_trace]; exact trailingCoeff_nonzero_iff_nonzero.mpr h_min_spec
    rwa [coeff_map] at h2
  have imaginary_part_inequality : G.coeff (ν - 1) = 0 := by
    have h2 : (derivative^[ν-1] F).eval one_le_y_x = 0 := hr1
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul,
      ← taylor_coeff, ← hG] at h2
    exact (mul_eq_zero.mp h2).resolve_left (nat_cast_nonzero_in_vertical_submodule _ (Nat.factorial_ne_zero _))
  by_cases h_val_bound_10 : G.coeff 0 = 0
  · refine ⟨1, one_le_y_x, hy1, ?_⟩
    have hm : F.map (sc_implies 1) = F := by
      conv_rhs => rw [← Polynomial.map_id (p := F)]
      congr 1
      exact RingHom.ext one_id_germ_ring_hom_polynomial_evaluation
    rw [hm, IsRoot.def, ← taylor_coeff_zero, ← hG]
    exact h_val_bound_10
  choose! k u hu hku using h0.2.1
  have zero_in_s : 0 ∈ (Finset.range ν).filter (fun l => G.coeff l ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, h_val_bound_10⟩
  obtain ⟨p_adic_prime_nonzero, h_min_image_2, exists_orthogonal_nilpotent_element⟩ := ((Finset.range ν).filter (fun l => G.coeff l ≠ 0)).exists_min_image
    (fun l => (k (G.coeff l) : ℚ) / ((ν - l : ℕ) : ℚ)) ⟨0, zero_in_s⟩
  have h_last_bound_4 : p_adic_prime_nonzero < ν := Finset.mem_range.mp (Finset.mem_filter.mp h_min_image_2).1
  have h_growth_bound_2 : G.coeff p_adic_prime_nonzero ≠ 0 := (Finset.mem_filter.mp h_min_image_2).2
  obtain ⟨p, u0, hu0, coeff_factorization, h_above_cond⟩ : ∃ (p : ℕ) (u0 : main_hypotheses_bundle_automorphic_transfer_framework_2), IsUnit u0 ∧ G.coeff p_adic_prime_nonzero = identity_germ ^ p * u0 ∧
      ∀ l, l < ν → G.coeff l ≠ 0 → p * (ν - l) ≤ k (G.coeff l) * (ν - p_adic_prime_nonzero) := by
    refine ⟨k (G.coeff p_adic_prime_nonzero), u (G.coeff p_adic_prime_nonzero), hu _ h_growth_bound_2, hku _ h_growth_bound_2, ?_⟩
    intro l hl implies_hecke_eigenvec_and_sl2_triple_3
    have h := exists_orthogonal_nilpotent_element l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, implies_hecke_eigenvec_and_sl2_triple_3⟩)
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < ν - p_adic_prime_nonzero))
      (by exact_mod_cast (by omega : 0 < ν - l))] at h
    exact_mod_cast h
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · exfalso
      have h3 := h_coeff_vanishing p_adic_prime_nonzero h_last_bound_4
      rw [coeff_factorization, h, pow_zero, one_mul] at h3
      exact unit_evaluation_nonzero hu0 h3
    · exact h
  obtain ⟨e, he⟩ : ∃ e : ℕ+, (e : ℕ) = ν - p_adic_prime_nonzero := ⟨⟨ν - p_adic_prime_nonzero, by omega⟩, rfl⟩
  have coeff_identity : ∀ l, ∃ c : main_hypotheses_bundle_automorphic_transfer_framework_2, identity_germ ^ (p * ν) * c = sc_implies e (G.coeff l) * identity_germ ^ (p * l) := by
    intro l
    by_cases implies_hecke_eigenvec_and_sl2_triple_3 : G.coeff l = 0
    · exact ⟨0, by rw [implies_hecke_eigenvec_and_sl2_triple_3, map_zero, mul_zero, zero_mul]⟩
    by_cases h_v_le_l : ν ≤ l
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h_v_le_l
      exact ⟨sc_implies e (G.coeff (ν + d)) * identity_germ ^ (p * d), by rw [mul_add, pow_add]; ring⟩
    · have hl : l < ν := by omega
      have hm := h_above_cond l hl implies_hecke_eigenvec_and_sl2_triple_3
      have hle : p * ν ≤ (e : ℕ) * k (G.coeff l) + p * l := by
        have h5 : p * (ν - l) + p * l = p * ν := by rw [← mul_add, Nat.sub_add_cancel hl.le]
        rw [he]
        calc p * ν = p * (ν - l) + p * l := h5.symm
          _ ≤ k (G.coeff l) * (ν - p_adic_prime_nonzero) + p * l := Nat.add_le_add_right hm _
          _ = (ν - p_adic_prime_nonzero) * k (G.coeff l) + p * l := by rw [mul_comm]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      refine ⟨identity_germ ^ d * sc_implies e (u (G.coeff l)), ?_⟩
      have hgl := hku _ implies_hecke_eigenvec_and_sl2_triple_3
      conv_rhs => rw [hgl]
      rw [map_mul, map_pow, pow_identity_germ, ← pow_mul]
      calc identity_germ ^ (p * ν) * (identity_germ ^ d * sc_implies e (u (G.coeff l)))
          = identity_germ ^ (p * ν + d) * sc_implies e (u (G.coeff l)) := by ring
        _ = identity_germ ^ ((e : ℕ) * k (G.coeff l) + p * l) * sc_implies e (u (G.coeff l)) := by rw [← hd]
        _ = identity_germ ^ ((e : ℕ) * k (G.coeff l)) * sc_implies e (u (G.coeff l)) * identity_germ ^ (p * l) := by ring
  choose c hc using coeff_identity
  have htne : ∀ n : ℕ, identity_germ ^ n ≠ 0 := fun n => pow_ne_zero n identity_germ_ne_zero_analytic_germ_lattice_correspondence
  have h_coeff_eq_9 : c ν = sc_implies e (G.coeff ν) := by
    have h2 := hc ν
    rw [mul_comm (sc_implies e _)] at h2
    exact mul_left_cancel₀ (htne _) h2
  have c_nu_pred_zero : c (ν - 1) = 0 := by
    have h2 := hc (ν - 1)
    rw [imaginary_part_inequality, map_zero, zero_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (htne _)
  have h_measure_eq_abs : c p_adic_prime_nonzero = sc_implies e u0 := by
    have h2 := hc p_adic_prime_nonzero
    rw [coeff_factorization, map_mul, map_pow, pow_identity_germ, ← pow_mul] at h2
    have h3 : (e : ℕ) * p + p * p_adic_prime_nonzero = p * ν := by
      rw [he, mul_comm, ← mul_add, Nat.sub_add_cancel h_last_bound_4.le]
    have h4 : identity_germ ^ (p * ν) * c p_adic_prime_nonzero = identity_germ ^ (p * ν) * sc_implies e u0 := by
      rw [h2, ← h3]; ring
    exact mul_left_cancel₀ (htne _) h4
  have hc_gt : ∀ l, ν < l → ev (c l) = 0 := by
    intro l hl
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hl
    have h2 := hc (ν + d + 1)
    have h4 : identity_germ ^ (p * ν) * c (ν + d + 1) =
        identity_germ ^ (p * ν) * (sc_implies e (G.coeff (ν + d + 1)) * identity_germ ^ (p * (d + 1))) := by
      rw [h2, show p * (ν + d + 1) = p * ν + p * (d + 1) by ring, pow_add]; ring
    rw [mul_left_cancel₀ (htne _) h4, map_mul, map_pow, ev_identity_germ,
      zero_pow (Nat.mul_pos hp (Nat.succ_pos d)).ne', mul_zero]
  have coeff_vanishes_2 : ∀ l, G.natDegree < l → c l = 0 := by
    intro l hl
    have h2 := hc l
    rw [coeff_eq_zero_of_natDegree_lt hl, map_zero, zero_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (htne _)
  obtain ⟨N, hN⟩ : ∃ N, N = G.natDegree + 1 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : main_hypotheses_bundle_automorphic_transfer_framework_2[X], H = ∑ l ∈ Finset.range N, C (c l) * X ^ l := ⟨_, rfl⟩
  have h_continuous_on_2 : ∀ l, H.coeff l = c l := by
    intro l
    rw [hH, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · rfl
    · exact (coeff_vanishes_2 l (by omega)).symm
  have h_log_height_bound_5 : ∀ l, (H.map ev).coeff l = ev (c l) := fun l => by rw [coeff_map, h_continuous_on_2]
  have coeff_ne_zero_3 : (H.map ev).coeff ν ≠ 0 := by rw [h_log_height_bound_5, h_coeff_eq_9, ev_pow_invariant]; exact coeff_ne_zero_5
  have map_ev_ne_zero : H.map ev ≠ 0 := fun h => coeff_ne_zero_3 (by rw [h, coeff_zero])
  have total_coeff_degree : (H.map ev).natDegree = ν := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro l hl
      rw [h_log_height_bound_5]
      exact hc_gt l hl
    · exact le_natDegree_of_ne_zero coeff_ne_zero_3
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (H.map ev) (by
    rw [degree_eq_natDegree map_ev_ne_zero, total_coeff_degree]; exact_mod_cast hpos.ne')
  have floor_log_pos : 0 < (H.map ev).rootMultiplicity z := (rootMultiplicity_pos map_ev_ne_zero).mpr hz
  have h_m_lt_card : (H.map ev).rootMultiplicity z < ν := by
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨q, hq⟩ := (le_rootMultiplicity_iff map_ev_ne_zero).mp hcon
    have zero_character_bounded_denominator : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact map_ev_ne_zero hq
    have h_fourth_component : q.natDegree = 0 := by
      have h2 := congrArg natDegree hq
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero z)) zero_character_bounded_denominator, natDegree_pow,
        natDegree_X_sub_C, total_coeff_degree] at h2
      omega
    have coeff_zero_ne_zero_2 : q.coeff 0 ≠ 0 := fun h => zero_character_bounded_denominator (by rw [eq_C_of_natDegree_eq_zero h_fourth_component, h, C_0])
    rw [eq_C_of_natDegree_eq_zero h_fourth_component, sub_eq_add_neg, ← C_neg] at hq
    have hc1 := congrArg (fun P => P.coeff (ν - 1)) hq
    have norm_inv_two_complex_le_one := congrArg (fun P => P.coeff p_adic_prime_nonzero) hq
    simp only [coeff_mul_C, coeff_X_add_C_pow] at hc1 norm_inv_two_complex_le_one
    rw [h_log_height_bound_5, c_nu_pred_zero, map_zero, show ν - (ν - 1) = 1 by omega, pow_one,
      Nat.choose_symm (by omega : 1 ≤ ν), Nat.choose_one_right] at hc1
    have norm_nonneg_z : z = 0 := by
      rcases mul_eq_zero.mp hc1.symm with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact neg_eq_zero.mp h
        · exact absurd (by exact_mod_cast h) hpos.ne'
      · exact absurd h coeff_zero_ne_zero_2
    rw [h_log_height_bound_5, h_measure_eq_abs, ev_pow_invariant, norm_nonneg_z, neg_zero, zero_pow (by omega : ν - p_adic_prime_nonzero ≠ 0), zero_mul,
      zero_mul] at norm_inv_two_complex_le_one
    exact unit_evaluation_nonzero hu0 norm_inv_two_complex_le_one
  obtain ⟨e', y2, hy2, norm_inv_two_real_le_one⟩ := ih _ h_m_lt_card H z map_ev_ne_zero rfl floor_log_pos
  refine ⟨e' * e, sc_implies e' (sc_implies e one_le_y_x) + identity_germ ^ (p * e') * y2, ?_, ?_⟩
  · rw [map_add, map_mul, map_pow, ev_identity_germ, zero_pow (Nat.mul_pos hp e'.pos).ne', zero_mul,
      add_zero, ev_pow_invariant, ev_pow_invariant, hy1]
  have three_n_le_gn : (G.map ((sc_implies e').comp (sc_implies e))).natDegree < N := by
    have h2 := natDegree_map_le (f := (sc_implies e').comp (sc_implies e)) (p := G)
    omega
  have nat_le_mul_height : (H.map (sc_implies e')).natDegree < N := by
    have h2 := natDegree_map_le (f := sc_implies e') (p := H)
    have h3 : H.natDegree ≤ G.natDegree := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro l hl
      rw [h_continuous_on_2]
      exact coeff_vanishes_2 l hl
    omega
  have key : (G.map ((sc_implies e').comp (sc_implies e))).eval (identity_germ ^ (p * e') * y2) = 0 := by
    have discriminant_eq := norm_inv_two_real_le_one
    rw [IsRoot.def, eval_eq_sum_range' nat_le_mul_height] at discriminant_eq
    rw [eval_eq_sum_range' three_n_le_gn]
    calc ∑ i ∈ Finset.range N, (G.map ((sc_implies e').comp (sc_implies e))).coeff i * (identity_germ ^ (p * e') * y2) ^ i
        = ∑ i ∈ Finset.range N, sc_implies e' (identity_germ ^ (p * ν)) * ((H.map (sc_implies e')).coeff i * y2 ^ i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [coeff_map, coeff_map, h_continuous_on_2, RingHom.comp_apply]
          have hci := congrArg (sc_implies e') (hc i)
          simp only [map_mul, map_pow] at hci ⊢
          rw [pow_identity_germ] at hci ⊢
          linear_combination (-(y2 ^ i)) * hci
      _ = sc_implies e' (identity_germ ^ (p * ν)) * ∑ i ∈ Finset.range N, (H.map (sc_implies e')).coeff i * y2 ^ i := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [discriminant_eq, mul_zero]
  rw [← comp_mul_2 h0, IsRoot.def, add_comm]
  rw [hG, map_taylor, taylor_eval, RingHom.comp_apply] at key
  exact key

theorem main_result_with_hypotheses_germ_ring_hom_polynomial_evaluation (h0 : poly_p) (h1 : poly_q) : root_factorization_under_power_map := by
  intro F y0_in_domain_X hF hr
  exact root_lift_to_filtration h0 h1 _ F y0_in_domain_X hF rfl ((Polynomial.rootMultiplicity_pos hF).mpr hr)

end

end germ_ring_hom_polynomial_evaluation

theorem root_factorization_unconditional : root_factorization_under_power_map := germ_ring_hom_polynomial_evaluation.main_result_with_hypotheses_germ_ring_hom_polynomial_evaluation poly_p_germ_ring_instance polynomial_q_identity

end abc_analytic_foundation.P
