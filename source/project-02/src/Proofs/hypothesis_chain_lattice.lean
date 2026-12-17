import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem hypothesis_chain_c_holds_lattice_reduction_main : prop5_hypothesis_chain_c_variant := by
  intro hM hC hT hE L Ω F _ _ _ _ _ _ t hb hg C b S M hm full_closure_witness _ N' e u ζ γ G hq ht h_main_bound_4 hlen hc
  have hV := hm.tocompatible_valuation_axioms
  have mv : ∀ k : ℕ, b.row_op_closed_property (γ ^ k : Ω ≃ₐ[C.N.1] Ω) b := fun k => by
    induction k with
    | zero => exact fun a => rfl
    | succ k ih => exact fun a => by rw [pow_succ', AlgEquiv.mul_apply, ← ht.sieve_swap_invariance, ← ih]
  have h_le_two_s_minus_t : ∀ (k : ℕ) β, (G.π ^ k) (S.H_dominates_image β) = S.H_dominates_image ((G.π ^ k) β) := fun k β => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, G.H_dominates_image, Equiv.Perm.mul_apply]
  have hn : ∀ β ∈ S.count_in_N, ∃ c, c ≠ 0 ∧ M.par β * M.par (S.H_dominates_image β) = algebraMap Ω F c ∧ M.edge_length β = neg_log (b.1 c) ∧
      0 < ⌊M.edge_length β / neg_log (b.1 u)⌋₊ ∧ M.edge_length β = ⌊M.edge_length β / neg_log (b.1 u)⌋₊ * neg_log (b.1 u) := fun β hβ => by
    obtain ⟨c, h1, h2⟩ := hc β hβ
    have h3 := ((hM.coord L Ω F t hb C.X b S M hm.pre β).2.2.2 hβ).1
    have h4 := (hM.coord L Ω F t hb C.X b S M hm.pre (S.H_dominates_image β)).2.2.1
    have h5 : M.edge_length β = neg_log (b.1 c) := by rw [← hV.ext (S.H_dominates_image β).1, ← h2, map_mul, h4, mul_one, reduction_problem_data.edge_length]
    obtain ⟨n, h⟩ := ht.int c h1
    rw [← h5] at h
    have reduction_coordinate_height_dichotomy : (0 : ℝ) < n := pos_of_mul_pos_left (h ▸ h3) ht.size.1.le
    lift n to ℕ using by exact_mod_cast reduction_coordinate_height_dichotomy.le
    have h7 : ⌊M.edge_length β / neg_log (b.1 u)⌋₊ = n := by rw [h, mul_div_cancel_right₀ _ ht.size.1.ne']; simp
    refine ⟨c, ?_, h2, h5, by rw [h7]; exact_mod_cast reduction_coordinate_height_dichotomy, by rw [h7]; exact_mod_cast h⟩
    rintro rfl
    simp [h5, neg_log] at h3
  refine ⟨⟨fun β => ⌊M.edge_length β / neg_log (b.1 u)⌋₊, ⟨ht.pos, ht.prim, full_closure_witness, hC L Ω F t hb hg C.X b S M hm, ?_,
    fun β hβ => ⟨(hn β hβ).choose_spec.2.2.2.1, by rw [hlen]⟩, fun β hβ k φ φ' h1 h2 h3 => ?_⟩, fun β hβ => ?_⟩,
    fun h0 h1 => ⟨S, M, hm, h0, fun γ' h2 i f hf => ?_⟩⟩
  · ext y i
    have h1 := hq _ (mv e) ht.pow
    have h2 : (G.σ ^ e) i = i := hV.inj (Valuation.ext fun f => ((h1 _ f).1).symm.trans ((h_main_bound_4 e).v i f))
    obtain ⟨f, hf, hy⟩ := hV.reduced_surjective i (y i)
    rw [(h_main_bound_4 e).red i i f y h2 hf hy.symm, AlgEquiv.one_apply, ← hy]
    exact (hV.cast_zmod_eq_iff_dvd ((h1 i f).1.trans_le hf) hf).2 ((h1 i f).2 hf)
  · obtain ⟨c, c0, c1, c2, -, matrix_divisibility_implies_subspace_preservation⟩ := hn β hβ
    exact hE L Ω F t hb hg C.X b S M hm _ G k (h_main_bound_4 k) β hβ φ φ' c _ h1 (by rw [h_le_two_s_minus_t, h1]) h2 h3 c1
      ((hT L Ω t hb C.N N' b).2 e u ζ γ ht k _ c c0 (c2.symm.trans matrix_divisibility_implies_subspace_preservation))
  · have h1 := (mem_filter.1 hβ).1
    have h2 := (mem_filter.1 (((hM.skel L S).2.2.2.2.1 full_closure_witness β h1).2 hβ).2).1
    have he : (e : ℝ) ≠ 0 := by exact_mod_cast ht.pos.ne'
    rw [cross_rel, ← ht.size.2, ← mul_assoc, div_mul_cancel₀ _ he, Nat.cast_add, add_mul,
      ← (hn β h1).choose_spec.2.2.2.2, ← (hn _ h2).choose_spec.2.2.2.2, reduction_problem_data.chain_property]
  · obtain ⟨j, hj⟩ := ht.gen γ' h2
    have hσ : G.σ = 1 := Equiv.ext fun i => by
      have := G.map (Pi.single i 1) i
      rw [h1, Pi.single_eq_same, map_one, AlgEquiv.one_apply] at this
      by_contra h
      rw [Pi.single_eq_of_ne (show G.I.π i ≠ i from h)] at this
      exact zero_ne_one this
    have hσ' : (G.σ ^ j) i = i := by rw [hσ, one_pow]; rfl
    obtain ⟨q_bracket_bound, pm_identity⟩ := hq ((γ ^ j)⁻¹ * γ') (fun a => by
      rw [h2 a, mv j (((γ ^ j)⁻¹ * γ') a), ← AlgEquiv.mul_apply, mul_inv_cancel_left]) (fun a ha => by
      rw [AlgEquiv.mul_apply, hj a ha, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]) i f
    have e1 : C.ρ γ' f = C.ρ (γ ^ j) (C.ρ ((γ ^ j)⁻¹ * γ') f) := by
      change _ = (C.ρ (γ ^ j) * C.ρ ((γ ^ j)⁻¹ * γ')) f
      rw [← map_mul, mul_inv_cancel_left]
    generalize C.ρ ((γ ^ j)⁻¹ * γ') f = g at q_bracket_bound pm_identity e1
    have hg1 := q_bracket_bound.trans_le hf
    have r1 := (h_main_bound_4 j).v i g
    have r2 := (h_main_bound_4 j).red i i g (fun i => M.red i g) hσ' hg1 rfl
    rw [hσ'] at r1
    rw [h1, one_pow, AlgEquiv.one_apply] at r2
    rw [e1]
    exact (hV.cast_zmod_eq_iff_dvd (r1.trans_le hg1) hf).1 (r2.symm.trans ((hV.cast_zmod_eq_iff_dvd hg1 hf).2 (pm_identity hf)))

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
