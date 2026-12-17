import Proofs.hahn_series_algebra_map
import Proofs.germ_structure_implications

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem

open coefficient_bundle (pair_with_step_bound)
open root_continuation_monodromy (root_continuity_axiom puiseux_root_resolution)
open coefficient_bundle (pair_with_step_bound)
open root_continuation_monodromy (root_continuity_axiom puiseux_root_resolution)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace polynomial_root_scaling

open Polynomial

theorem derivative_commutes_scale_roots {R : Type*} [CommRing R] [IsAddTorsionFree R] (p : Polynomial R)
    (r : R) : derivative (p.scaleRoots r) = (derivative p).scaleRoots r := by
  ext i
  simp only [coeff_derivative, coeff_scaleRoots, natDegree_derivative]
  rw [show p.natDegree - (i + 1) = p.natDegree - 1 - i by omega]
  ring

theorem scale_roots_preserves_separability {R : Type*} [CommRing R] [IsAddTorsionFree R] {p : Polynomial R}
    (hp : p.Separable) {r : R} (hr : IsUnit r) : (p.scaleRoots r).Separable := by
  unfold Polynomial.Separable at hp ⊢
  rw [derivative_commutes_scale_roots]
  exact isCoprime_scaleRoots _ _ _ hr hp

theorem polynomial_map_germ_vanishes_eventually {α R : Type*} [CommRing R] {l : Filter α} (P : Polynomial (α → R))
    (h : P.map (Filter.Germ.coeRingHom l) = 0) :
    ∀ᶠ x in l, P.map (Pi.evalRingHom (fun _ => R) x) = 0 := by
  have hc : ∀ n ∈ P.support, ∀ᶠ x in l, P.coeff n x = 0 := by
    intro n _
    have h1 := congrArg (fun Q => Polynomial.coeff Q n) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    have h2 : ((P.coeff n : α → R) : l.Germ R) = ((0 : α → R) : l.Germ R) := h1
    exact Filter.Germ.coe_eq.1 h2
  filter_upwards [(Filter.eventually_all_finset _).2 hc] with x hx
  ext n
  simp only [Polynomial.coeff_map, Pi.evalRingHom_apply, Polynomial.coeff_zero]
  by_cases hn : n ∈ P.support
  · exact hx n hn
  · rw [Polynomial.notMem_support_iff.1 hn]
    rfl

theorem valuation_subring_membership_criterion_polynomial_root_scaling {K : Type} [Field K] (O : ValuationSubring K) (s : Kˣ)
    (hs : O.valuation (s : K) < 1) (c : K) (n : ℤ) (hc : O.valuation c = O.valuation (s ^ n : Kˣ))
    (k : ℕ) (hk : 0 ≤ n + k) : c * (s : K) ^ k ∈ O := by
  have kernel_nonzero : O.valuation (s : K) ≠ 0 := (Valuation.ne_zero_iff _).2 s.ne_zero
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, hc, Units.val_zpow_eq_zpow_val,
    map_zpow₀, map_pow, ← zpow_natCast, ← zpow_add₀ kernel_nonzero]
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hk
  rw [hj, zpow_natCast]
  exact pow_le_one₀ zero_le hs.le

end polynomial_root_scaling

namespace polynomial_root_scaling

open Polynomial

theorem h_vanishes_on_U : implication_chain_to_germ_structure_main_theorem_2 := by
  intro _ puiseux_root_resolution_theorem manifold_implies G L _ _ hfin
  obtain ⟨-, hs1, add_order_eq_n, house_pow_le_pow_house, -⟩ := manifold_implies G
  let pb := Field.powerBasisOfFiniteOfSeparable G.K L
  have hint : IsIntegral G.K pb.gen := pb.isIntegral_gen
  set p := minpoly G.K pb.gen with hp
  have pm_intertwining : p.Monic := minpoly.monic hint
  have h_separable_6 : p.Separable := Algebra.IsSeparable.isSeparable G.K pb.gen
  set d := p.natDegree with iterated_deriv_eq
  have hd : 0 < d := minpoly.natDegree_pos hint
  have hex : ∀ i, ∃ n : ℤ, p.coeff i = 0 ∨
      G.O.valuation (p.coeff i) = G.O.valuation (G.s ^ n : G.Kˣ) := by
    intro i
    by_cases h : p.coeff i = 0
    · exact ⟨0, Or.inl h⟩
    · obtain ⟨n, hn⟩ := add_order_eq_n _ h
      exact ⟨n, Or.inr hn⟩
  choose n hn using hex
  set M := ∑ i ∈ Finset.range d, (-(n i)).toNat with hM
  set r : G.K := (G.s : G.K) ^ M with hr
  have ball_subset_x : IsUnit r := by rw [hr]; exact G.s.isUnit.pow M
  set q := p.scaleRoots r with hq
  have hqm : q.Monic := (monic_scaleRoots_iff r).2 pm_intertwining
  have h_fourth_component_3 : q.natDegree = d := natDegree_scaleRoots p r
  have h_separable : q.Separable := scale_roots_preserves_separability h_separable_6 ball_subset_x
  have h_deg : ∀ i : ℕ, i < d → q.coeff i ∈ G.O := by
    intro i hi
    rw [hq, coeff_scaleRoots, hr, ← pow_mul]
    rcases hn i with h0 | frame_derivative_formula
    · rw [h0, zero_mul]; exact G.O.zero_mem
    · apply valuation_subring_membership_criterion_polynomial_root_scaling G.O G.s hs1 _ (n i) frame_derivative_formula
      have h1 : (-(n i)).toNat ≤ M :=
        Finset.single_le_sum (f := fun j => (-(n j)).toNat) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 hi)
      have h2 : M ≤ M * (p.natDegree - i) := Nat.le_mul_of_pos_right _ (by omega)
      have h3 : ((-(n i)).toNat : ℤ) ≤ ((M * (p.natDegree - i) : ℕ) : ℤ) := by
        exact_mod_cast h1.trans h2
      omega
  choose f hf using fun i : Fin d => (G.mem _).1 (h_deg i i.2)
  let b : ℂ → Fin d → ℂ := fun s i => f i s
  have hb : AnalyticAt ℂ b 0 := AnalyticAt.pi fun i => (hf i).1
  have q_expansion : q = X ^ d + ∑ i : Fin d, C (q.coeff i) * X ^ (i : ℕ) := by
    conv_lhs => rw [hqm.as_sum, h_fourth_component_3]
    rw [Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * X ^ i) d]
  set cr := Filter.Germ.coeRingHom (R := ℂ) (𝓝[≠] (0 : ℂ)) with h_basis_ext
  let Q : Polynomial (ℂ → ℂ) := X ^ d + ∑ i : Fin d, C (f i) * X ^ (i : ℕ)
  have hQ : Q.map cr = q.map G.ι := by
    rw [q_expansion]
    simp only [Q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hf i).2]
    rfl
  have hQs : ∀ s, Q.map (Pi.evalRingHom (fun _ => ℂ) s) = bounded_height_framework.height_bound_conjectures_2.pad_with_N (b s) := by
    intro s
    simp [Q, b, bounded_height_framework.height_bound_conjectures_2.pad_with_N, Polynomial.map_sum]
  have hsep : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (bounded_height_framework.height_bound_conjectures_2.pad_with_N (b s)).Separable := by
    obtain ⟨u, v, huv⟩ := h_separable
    have hsurj : Function.Surjective cr := fun g => Filter.Germ.inductionOn g fun h => ⟨h, rfl⟩
    obtain ⟨U, hU⟩ := Polynomial.map_surjective cr hsurj (u.map G.ι)
    obtain ⟨V, hV⟩ := Polynomial.map_surjective cr hsurj (v.map G.ι)
    have h0 : (U * Q + V * derivative Q - 1).map cr = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        ← derivative_map, hU, hV, hQ, Polynomial.map_one, derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul, ← Polynomial.map_add, huv, Polynomial.map_one, sub_self]
    filter_upwards [polynomial_map_germ_vanishes_eventually _ h0] with s hs
    refine ⟨U.map (Pi.evalRingHom _ s), V.map (Pi.evalRingHom _ s), ?_⟩
    rw [← hQs, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add]
    rw [Polynomial.map_sub, Polynomial.map_one, sub_eq_zero] at hs
    exact hs
  obtain ⟨N, y, hN, hy, homogeneous_form_eval_diophantine_approximation_main_2⟩ := puiseux_root_resolution_theorem d b hb hsep
  let Y : ℂ → ℂ := fun s => y s ⟨0, hd⟩
  have hY : AnalyticAt ℂ Y 0 := (analyticAt_pi_iff (f := fun i s => y s i)).1 hy ⟨0, hd⟩
  obtain ⟨γ, hγ⟩ := (G.range Y).2 hY.meromorphicAt
  obtain ⟨h_tau_exists_2, tau_n_le_inv_j, -⟩ := house_pow_le_pow_house N hN
  have bounded_integral_power_and_root : q.eval₂ h_tau_exists_2 γ = 0 := by
    apply G.ι.injective
    rw [map_zero]
    have h_third_component_6 : ∀ i : Fin d, G.ι (h_tau_exists_2 (q.coeff i)) = cr (fun s => f i (s ^ N)) :=
      fun i => tau_n_le_inv_j _ _ (hf i).2
    have hγ' : G.ι γ = cr Y := hγ
    calc G.ι (q.eval₂ h_tau_exists_2 γ)
        = cr (Y ^ d + ∑ i : Fin d, (fun s => f i (s ^ N)) * Y ^ (i : ℕ)) := by
          conv_lhs => rw [q_expansion]
          simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, map_add,
            map_pow, map_sum, map_mul, hγ', h_third_component_6]
      _ = cr 0 := by
          apply Filter.Germ.coe_eq.2
          filter_upwards [nhdsWithin_le_nhds homogeneous_form_eval_diophantine_approximation_main_2] with s hs
          have he := congrArg (Polynomial.eval (Y s)) hs
          rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (by simp [Y])] at he
          simpa [bounded_height_framework.height_bound_conjectures_2.pad_with_N, eval_finsetSum, b, Finset.sum_apply] using he
      _ = 0 := map_zero cr
  have imag_part_lower_bound : h_tau_exists_2 r ≠ 0 := (map_ne_zero h_tau_exists_2).2 ball_subset_x.ne_zero
  set x := γ / h_tau_exists_2 r with hx
  have hpx : p.eval₂ h_tau_exists_2 x = 0 := by
    have h := scaleRoots_eval₂_mul (p := p) h_tau_exists_2 x r
    rw [hx, mul_div_cancel₀ _ imag_part_lower_bound, ← hq, bounded_integral_power_and_root] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ imag_part_lower_bound)
  have hp0 : p ≠ 0 := pm_intertwining.ne_zero
  have exists_orthogonal_nilpotent_element : minpoly G.K pb.gen = minpoly G.K (AdjoinRoot.powerBasis hp0).gen :=
    (AdjoinRoot.minpoly_powerBasis_gen_of_monic pm_intertwining).symm
  let tau_map : L →+* G.K :=
    (AdjoinRoot.lift h_tau_exists_2 x hpx).comp (pb.equivOfMinpoly (AdjoinRoot.powerBasis hp0) exists_orthogonal_nilpotent_element).toRingHom
  have term_txxhqi : ∀ a, tau_map (algebraMap G.K L a) = h_tau_exists_2 a := by
    intro a
    show AdjoinRoot.lift h_tau_exists_2 x hpx ((pb.equivOfMinpoly _ exists_orthogonal_nilpotent_element) (algebraMap G.K L a)) = h_tau_exists_2 a
    rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  refine ⟨N, hN, tau_map, fun a g hg => ?_⟩
  show G.ι (tau_map (algebraMap G.K L a)) = _
  rw [term_txxhqi]
  exact tau_n_le_inv_j a g hg

end polynomial_root_scaling

theorem polynomial_root_scaling : implication_chain_to_germ_structure_main_theorem_2 := by
  exact polynomial_root_scaling.h_vanishes_on_U

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem
